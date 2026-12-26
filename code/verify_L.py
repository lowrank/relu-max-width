"""Exact proof check for the certificate identity, Proposition 6.9 of paper/main.tex.

For a reduced set function g on [5] and an ordering pi of [5], the chain vector is
v = (g(S_1), ..., g(S_4)), with S_j the first j elements of pi.  Put
    Y(v) = kappa(sign pattern of v) * |first nonzero entry of v|,
with kappa from the table below (kappa = 0 on non-mixed patterns, kappa(-s) = kappa(s)).
Claim (*): for every star g = (1 - s_b) * psi (psi additive) and every additive g with
g([5]) = 0,
    content(g) := sum_S (-1)^(5-|S|) max(g(S), 0) = sum_pi Y(v_g(pi)).

Both sides are linear on each face of the resonance arrangement {w(S) = 0 : S in [4]}
(w = star weights, or the first four coordinates of the additive g).  The script
  1. enumerates the faces (LP), gives each an exact rational witness point, and checks the
     face count on every flat against Zaslavsky's formula (so the list is complete);
  2. on every face, checks that (*) holds as an identity of linear forms on its span.
Exact rational arithmetic throughout, apart from the LP used to find candidate faces.
"""
import itertools
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
import sympy as sp
from scipy.optimize import linprog

K24 = {  # kappa * 24, patterns normalised so that the first nonzero sign is '+'
    '+++-': 4, '++-+': -9, '++--': -5, '+-++': 6, '+-+-': 10, '+--+': -3, '+---': 1,
    '++-0': -3, '+-+0': 6, '+--0': 3, '+-00': 0,
    '+0+-': 7, '+0-+': -6, '+0--': 1, '+0-0': 3, '++0-': -4, '+-0+': 4, '+-0-': 0,
    '+00-': 0, '0++-': 0, '0+0-': 0, '0+-+': 0, '0+-0': 0, '0+--': 0, '00+-': 0}
SYM = {1: '+', -1: '-', 0: '0'}


def kappa(s):
    if not (1 in s and -1 in s):
        return F(0)
    f = next(x for x in s if x)
    return F(K24[''.join(SYM[f * x] for x in s)], 24)


SUBS = [S for r in range(1, 5) for S in itertools.combinations(range(4), r)]
IDX = {frozenset(S): i for i, S in enumerate(SUBS)}
NORMALS = [[1 if i in S else 0 for i in range(4)] for S in SUBS]


def lp_point(sig):
    ub, bu, eq, be = [], [], [], []
    for h, s in zip(NORMALS, sig):
        if s:
            ub.append([-s * x for x in h]); bu.append(-1)
        else:
            eq.append(h); be.append(0)
    r = linprog(np.zeros(4), A_ub=ub or None, b_ub=bu or None, A_eq=eq or None,
                b_eq=be or None, bounds=[(None, None)] * 4, method='highs')
    return r.x if r.status == 0 else None


def exact_witness(sig, x):
    """Round x, project exactly onto the flat of sig, check every sign exactly."""
    Z = [NORMALS[i] for i, s in enumerate(sig) if s == 0]
    p = sp.Matrix([sp.Rational(round(float(t) * 10**6), 10**6) for t in x])
    if Z:
        A = sp.Matrix(Z)
        B = A.T * (A * A.T).pinv() * A          # exact projector onto the row space
        p = p - B * p
    pl = [sp.nsimplify(p[i, 0]) for i in range(4)]
    vals = [sp.Add(*[h[i] * pl[i] for i in range(4)]) for h in NORMALS]
    return all(sp.sign(v) == s for v, s in zip(vals, sig))


def enumerate_faces():
    faces = []

    def dfs(sig):
        x = lp_point(sig)
        if x is None:
            return
        if len(sig) == 15:
            assert exact_witness(sig, x), sig
            faces.append(tuple(sig))
            return
        for s in (1, 0, -1):
            dfs(sig + [s])
    dfs([])
    return faces


def zaslavsky_check(faces):
    vec = [sp.Matrix([h]) for h in NORMALS]

    def rank(Z):
        return sp.Matrix.vstack(*[vec[i] for i in Z]).rank() if Z else 0

    def closure(Z):
        r = rank(Z)
        return frozenset(i for i in range(15) if rank(list(Z) + [i]) == r)
    flats, frontier = {frozenset()}, {frozenset()}
    while frontier:
        new = {closure(list(X) + [i]) for X in frontier for i in range(15) if i not in X}
        new -= flats
        flats |= new
        frontier = new
    above = {X: [Y for Y in flats if X <= Y] for X in flats}

    @lru_cache(None)
    def mu(X, Y):
        return 1 if X == Y else -sum(mu(X, Z) for Z in above[X] if Z <= Y and Z != Y)
    found = {}
    for f in faces:
        X = frozenset(i for i, s in enumerate(f) if s == 0)
        found[X] = found.get(X, 0) + 1
    ok = all(found.get(X, 0) == sum(abs(mu(X, Y)) for Y in above[X]) for X in flats)
    return ok and sum(found.values()) == len(faces), len(flats)


PERMS = list(itertools.permutations(range(5)))


def unit(S):
    return [F(1) if i in S else F(0) for i in range(4)]


def check_face(sig, kind):
    """(*) on the face sig, as an identity of linear forms in w modulo the face's flat."""
    def val(S):
        S = frozenset(S)
        if not S or len(S) == 5:
            return unit(()), 0
        if kind == 'star':                       # centre b = 4, weights w on {0,1,2,3}
            return (unit(()), 0) if 4 in S else (unit(S), sig[IDX[S]])
        if 4 not in S:                           # additive, g({4}) = -(w0+w1+w2+w3)
            return unit(S), sig[IDX[S]]
        T = frozenset(range(4)) - (S - {4})
        return [-x for x in unit(T)], -sig[IDX[T]]
    lhs = [F(0)] * 4
    for r in range(6):
        for S in itertools.combinations(range(5), r):
            L, s = val(S)
            if s == 1:
                lhs = [a + (-1) ** (5 - r) * b for a, b in zip(lhs, L)]
    rhs = [F(0)] * 4
    for p in PERMS:
        ent = [val(p[:j]) for j in range(1, 5)]
        k = kappa(tuple(e[1] for e in ent))
        if k:
            L, sf = next(e for e in ent if e[1] != 0)
            rhs = [a + k * sf * b for a, b in zip(rhs, L)]
    D = sp.Matrix([[a - b for a, b in zip(lhs, rhs)]])
    if all(x == 0 for x in D):
        return True
    Z = [NORMALS[i] for i, s in enumerate(sig) if s == 0]
    return bool(Z) and sp.Matrix(Z).rank() == sp.Matrix.vstack(sp.Matrix(Z), D).rank()


if __name__ == '__main__':
    faces = enumerate_faces()
    ok, nflats = zaslavsky_check(faces)
    regions = sum(1 for f in faces if 0 not in f)
    print(f'faces {len(faces)}, regions {regions}, flats {nflats}, '
          f'Zaslavsky complete: {ok}')
    bad = {k: sum(not check_face(f, k) for f in faces) for k in ('star', 'additive')}
    print('faces where (*) fails:', bad)
    if ok and regions == 370 and not any(bad.values()):
        print('PASS')
    else:
        raise SystemExit('FAIL')

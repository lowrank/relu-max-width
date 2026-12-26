"""Generate the Lean certificate data for paper Proposition 6.9 (`ReluMax/Braid/CertData.lean`).

Setting. U = {0,...,4}. A set function on U is given on masks m < 32 (bit i <-> element i).
Two families, each parametrised by w in R^4, with w(T) = sum_{i in T} w_i for T a 4-bit mask:

* star at 4:  G(S) = w(S) if 4 notin S, and 0 if 4 in S;
* linear:     G(S) = w(S) if 4 notin S, and -w({0..3} minus S) if 4 in S (alpha_4 = -w({0..3})).

Every star (any centre) and every linear reduced function reduces to these, with the weights
sorted, by relabelling U (`ReluMax/Braid/Cert.lean`):

* star:   w_0 <= w_1 <= w_2 <= w_3;
* linear: w_0 <= w_1 <= w_2 <= w_3 <= -(w_0 + w_1 + w_2 + w_3).

For each family we build a sign decision tree over the 15 subset sums w(T), decided in the order
T = 1, 2, ..., 15, restricted to the sorted cone. A node at depth k has fixed the signs of the first k masks;
its children are the signs +, 0, - of the next mask.

* An infeasible child gets a Farkas certificate: integers c_j for the decided masks and naturals
  d_k for the cone rows with sum_j c_j 1_{T_j} + sum_k d_k r_k = 0, c_j >= 0 if s_j = +,
  c_j <= 0 if s_j = -, and c_j != 0 for some j with s_j != 0.
* A leaf (all 15 signs, a face F of the arrangement meeting the cone) gets integers D > 0 and
  mu_j, nonzero only where s_j = 0, with D (lhs - rhs) = sum_j mu_j 1_{T_j}, where 24 cont(G) =
  lhs . w and 24 sum_pi Y(v_G(pi)) = rhs . w on F. So cont(G) = sum_pi Y on F.

Everything is checked here in exact arithmetic before it is written; Lean checks it again in the
kernel. Usage: python3 code/gen_cert.py ReluMax/Braid/CertData.lean
"""
import itertools
import sys
from fractions import Fraction
from math import gcd, lcm

import numpy as np
import sympy
from scipy.optimize import linprog

MASKS = list(range(1, 16))  # the sign of w(T) is decided at depth T - 1
POS = {m: j for j, m in enumerate(MASKS)}
VEC = [[(m >> i) & 1 for i in range(4)] for m in MASKS]
CONE = {
    "star": [[-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1]],
    "lin": [[-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1], [-1, -1, -1, -2]],
}
K24 = {
    '+++-': 4, '++-+': -9, '++--': -5, '+-++': 6, '+-+-': 10, '+--+': -3, '+---': 1,
    '++-0': -3, '+-+0': 6, '+--0': 3, '+-00': 0,
    '+0+-': 7, '+0-+': -6, '+0--': 1, '+0-0': 3, '++0-': -4, '+-0+': 4, '+-0-': 0,
    '+00-': 0}
SYM = {1: '+', -1: '-', 0: '0'}
PERMS = list(itertools.permutations(range(5)))  # lexicographic, as `perms5` in Defs.lean


def bits(m):
    return [(m >> i) & 1 for i in range(4)]


def model(kind, m):
    """G at the 5-bit mask m as (eps, T): G(S) = eps * w(T); T = 0 means G(S) = 0."""
    if not m & 16:
        return (1, m) if m else (0, 0)
    if kind == "star":
        return (0, 0)
    t = 15 & ~m
    return (-1, t) if t else (0, 0)


def kappa24(s1, s2, s3):
    """24 kappa(+, s1, s2, s3); 0 off the table (as `kappa24` in Defs.lean)."""
    return K24.get('+' + SYM[s1] + SYM[s2] + SYM[s3], 0)


def sig_of(sig, t):
    return 0 if t == 0 else sig[POS[t]]


def lhs24(kind, sig):
    v = [0] * 4
    for m in range(32):
        e, t = model(kind, m)
        if e * sig_of(sig, t) > 0:
            sgn = (-1) ** (5 - bin(m).count("1"))
            for i in range(4):
                v[i] += 24 * sgn * e * bits(t)[i]
    return v


def rhs24(kind, sig):
    v = [0] * 4
    for p in PERMS:
        ent = []
        acc = 0
        for i in range(4):
            acc |= 1 << p[i]
            ent.append(model(kind, acc))
        e0, t0 = ent[0]
        s0 = e0 * sig_of(sig, t0)
        if s0 == 0:
            continue
        s = [s0 * e * sig_of(sig, t) for (e, t) in ent[1:]]
        k = kappa24(*s)
        for i in range(4):
            v[i] += k * sig_of(sig, t0) * bits(t0)[i]
    return v


def lp(A_ub, b_ub, A_eq, b_eq, n, bounds=None):
    r = linprog(np.zeros(n), A_ub=A_ub or None, b_ub=b_ub or None, A_eq=A_eq or None,
                b_eq=b_eq or None, bounds=bounds or [(None, None)] * n, method="highs-ds")
    return r


def feasible(kind, sig):
    ub, bu, eq, be = [], [], [], []
    for j, s in enumerate(sig):
        if s:
            ub.append([-s * x for x in VEC[j]]); bu.append(-1)
        else:
            eq.append(VEC[j]); be.append(0)
    for r in CONE[kind]:
        ub.append([-x for x in r]); bu.append(0)
    return lp(ub, bu, eq, be, 4).status == 0


def farkas(kind, sig):
    n, rows = len(sig), CONE[kind]
    nv = n + len(rows)
    A_eq = [[VEC[j][i] for j in range(n)] + [r[i] for r in rows] for i in range(4)]
    b_eq = [0] * 4
    A_eq.append([sig[j] for j in range(n)] + [0] * len(rows))
    b_eq.append(1)
    bounds = [((0, None) if s > 0 else (None, 0) if s < 0 else (None, None)) for s in sig]
    bounds += [(0, None)] * len(rows)
    r = lp(None, None, A_eq, b_eq, nv, bounds)
    assert r.status == 0, (kind, sig)
    x = [Fraction(v).limit_denominator(1000) for v in r.x]
    L = 1
    for v in x:
        L = lcm(L, v.denominator)
    xi = [int(v * L) for v in x]
    g = 0
    for v in xi:
        g = gcd(g, abs(v))
    xi = [v // g for v in xi]
    c, d = xi[:n], xi[n:]
    assert farkas_ok(kind, sig, c, d), (kind, sig, r.x)
    return c, d


def farkas_ok(kind, sig, c, d):
    rows = CONE[kind]
    if any(sum(c[j] * VEC[j][i] for j in range(len(sig))) +
           sum(d[k] * rows[k][i] for k in range(len(rows))) != 0 for i in range(4)):
        return False
    if any(x < 0 for x in d):
        return False
    if any((s > 0 and x < 0) or (s < 0 and x > 0) for s, x in zip(sig, c)):
        return False
    return any(s != 0 and x != 0 for s, x in zip(sig, c))


def leaf_cert(kind, sig):
    diff = [a - b for a, b in zip(lhs24(kind, sig), rhs24(kind, sig))]
    zs = [j for j in range(15) if sig[j] == 0]
    if all(x == 0 for x in diff):
        return 1, [0] * 15
    M = sympy.Matrix([[VEC[j][i] for j in zs] for i in range(4)])
    sol, params = M.gauss_jordan_solve(sympy.Matrix(diff))[:2]
    sol = sol.subs({p: 0 for p in params})
    fr = [Fraction(int(sympy.fraction(x)[0]), int(sympy.fraction(x)[1])) for x in sol]
    D = 1
    for v in fr:
        D = lcm(D, v.denominator)
    mu = [0] * 15
    for j, v in zip(zs, fr):
        mu[j] = int(v * D)
    assert all(D * diff[i] == sum(mu[j] * VEC[j][i] for j in range(15)) for i in range(4))
    return D, mu


def build(kind, prefix, stats):
    if len(prefix) == 15:
        stats["leaf"] += 1
        return ("leaf",) + leaf_cert(kind, prefix)
    stats["node"] += 1
    kids = []
    for s in (1, 0, -1):
        t = prefix + (s,)
        if feasible(kind, t):
            kids.append(build(kind, t, stats))
        else:
            stats["bad"] += 1
            kids.append(("bad",) + farkas(kind, t))
    return ("node", kids)


def zz(x):
    return 2 * x if x >= 0 else -2 * x - 1


def lean_list(xs):
    return "[" + ",".join(str(x) for x in xs) + "]"


def emit(t):
    if t[0] == "leaf":
        return f"(leaf {t[1]} {lean_list(zz(x) for x in t[2])})"
    if t[0] == "bad":
        return f"(bad {lean_list(zz(x) for x in t[1])} {lean_list(t[2])})"
    return "(node " + " ".join(emit(k) for k in t[1]) + ")"


def wrap(body, indent="  ", width=98):
    lines, cur = [], indent
    for tok in body.split(" "):
        if len(cur) + len(tok) + 1 > width and cur.strip():
            lines.append(cur)
            cur = indent + "  " + tok
        else:
            cur = cur + (" " if cur.strip() else "") + tok
    lines.append(cur)
    return "\n".join(lines)


def main(out):
    parts = []
    for kind in ("star", "lin"):
        stats = {"node": 0, "bad": 0, "leaf": 0}
        tree = build(kind, (), stats)
        print(kind, stats, file=sys.stderr)
        name = {"star": "starTree", "lin": "linTree"}[kind]
        parts.append(
            f"/-- The sign tree for the {'star' if kind == 'star' else 'linear'} family "
            f"({stats['node']} nodes, {stats['bad']} Farkas certificates, {stats['leaf']} "
            f"leaves). -/\n"
            f"def {name} : STree :=\n{wrap(emit(tree))}\n")
    header = """module

public import ReluMax.Braid.CertCheck

@[expose] public section

/-!
# Certificate data for paper Proposition 6.9

Generated by `code/gen_cert.py`; do not edit. See that script and `ReluMax/Braid/CertCheck.lean`
for the format.
-/

namespace ReluMax.Braid.Cert

open STree

set_option maxHeartbeats 0
set_option maxRecDepth 20000

"""
    open(out, "w").write(header + "\n".join(parts) + "\nend ReluMax.Braid.Cert\n")


if __name__ == "__main__":
    main(sys.argv[1])

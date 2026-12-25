"""Exact search for identities  max_d(x) = L(x) + sum_k c_k |F_k(x)|,
F_k = integer combination of pairwise maxima m_ab (coefficients summing to 0),
L = combination of m_ab and x_a.  Each |F_k| costs one second-layer gate
(relu(F) = F/2 + |F|/2, F/2 goes into L), L costs 2 gates.  First layer: all
relu(x_a - x_b) plus a linear basis.

Exactness: on the chamber of an ordering, every m_ab is linear.  A sum
sum c_k |a_k . y| on that cone is linear iff, for every hyperplane meeting the
interior, the coefficients (times scale) cancel.  Translation-invariant forms
are described by partial sums S_1..S_{d-1} in sorted coordinates; a form is
>=0 on the chamber iff all S >= 0.
"""
import itertools, math, sys
import numpy as np
from scipy.optimize import linprog
from scipy import sparse


import os
SINGLE = bool(os.environ.get("SINGLE"))
def pairs(d):
    P = [(a, b) for a in range(d) for b in range(a + 1, d)]
    return P + [(a, a) for a in range(d)] if SINGLE else P


def dictionary(d, kinds=("2", "4"), allowed=None):
    P = pairs(d) if allowed is None else allowed
    idx = {p: i for i, p in enumerate(pairs(d))}
    forms = []
    ids = [idx[p] for p in P]
    if "2" in kinds:
        for i, j in itertools.combinations(ids, 2):
            forms.append(((i, 1), (j, -1)))
    if "4" in kinds:
        seen = set()
        for i, j in itertools.combinations(ids, 2):
            rest = [k for k in ids if k not in (i, j)]
            for k, l in itertools.combinations(rest, 2):
                key = frozenset([frozenset([i, j]), frozenset([k, l])])
                if key in seen:
                    continue
                seen.add(key)
                forms.append(((i, 1), (j, 1), (k, -1), (l, -1)))
    if "3" in kinds:   # m_A + m_B - 2 m_C
        for i, j in itertools.combinations(ids, 2):
            for k in ids:
                if k not in (i, j):
                    forms.append(((i, 1), (j, 1), (k, -2)))
    F = np.zeros((len(forms), len(pairs(d))), dtype=np.int64)
    for r, f in enumerate(forms):
        for i, c in f:
            F[r, i] += c
    return F


def chamber_maps(d, perms):
    """For each ordering (pi[0] largest), matrix A (npairs x d): m_ab -> y-position."""
    P = pairs(d)
    out = []
    for pi in perms:
        pos = {v: k for k, v in enumerate(pi)}
        A = np.zeros((len(P), d), dtype=np.int64)
        for r, (a, b) in enumerate(P):
            A[r, min(pos[a], pos[b])] = 1
        out.append((pi, pos, A))
    return out


def build_system(d, F, perms, use_singletons=True):
    """Rows: per chamber, d linear rows + one row per crossing hyperplane.
    Columns: forms (c_k) then L coefficients (pairs, then singletons)."""
    P = pairs(d)
    nF = F.shape[0]
    nL = len(P) + (d if use_singletons else 0)
    rows, cols, vals, rhs = [], [], [], []
    r0 = 0
    for pi, pos, A in chamber_maps(d, perms):
        V = F @ A                     # nF x d  (y-coords)
        S = np.cumsum(V, axis=1)[:, :-1]
        nonneg = (S >= 0).all(1)
        nonpos = (S <= 0).all(1)
        cross = ~(nonneg | nonpos)
        sgn = np.where(nonneg, 1, np.where(nonpos, -1, 0))
        # linear rows
        for k in np.nonzero(sgn)[0]:
            for j in np.nonzero(V[k])[0]:
                rows.append(r0 + j); cols.append(k); vals.append(sgn[k] * V[k, j])
        for r, (a, b) in enumerate(P):
            rows.append(r0 + min(pos[a], pos[b])); cols.append(nF + r); vals.append(1)
        if use_singletons:
            for a in range(d):
                rows.append(r0 + pos[a]); cols.append(nF + len(P) + a); vals.append(1)
        rhs += [1] + [0] * (d - 1)
        r0 += d
        # crossing groups
        ck = np.nonzero(cross)[0]
        if len(ck):
            Sc = S[ck]
            g = np.gcd.reduce(np.abs(Sc), axis=1)
            Sn = Sc // g[:, None]
            first = Sn[np.arange(len(ck)), (Sn != 0).argmax(1)]
            s = np.sign(first)
            Sn = Sn * s[:, None]
            lam = g * s       # |F| = |lam| |n.y|  -> coefficient |lam|
            keys, inv = np.unique(Sn, axis=0, return_inverse=True)
            inv = inv.ravel()
            for t, k in enumerate(ck):
                rows.append(r0 + inv[t]); cols.append(k); vals.append(abs(lam[t]))
            rhs += [0] * len(keys)
            r0 += len(keys)
    A = sparse.csr_matrix((vals, (rows, cols)), shape=(r0, nF + nL), dtype=float)
    return A, np.array(rhs, float), nF, nL


def solve_l1(A, b, nF, nL, weights=None, time_limit=300):
    w = np.ones(nF) if weights is None else weights
    # variables: c+ (nF), c- (nF), L (free, split too)
    Aeq = sparse.hstack([A[:, :nF], -A[:, :nF], A[:, nF:], -A[:, nF:]]).tocsr()
    cost = np.concatenate([w, w, 1e-6 * np.ones(2 * nL)])
    res = linprog(cost, A_eq=Aeq, b_eq=b, bounds=(0, None), method="highs",
                  options={"time_limit": time_limit, "presolve": True})
    if res.status != 0:
        return None, res
    x = res.x
    c = x[:nF] - x[nF:2 * nF]
    L = x[2 * nF:2 * nF + nL] - x[2 * nF + nL:]
    return (c, L), res


def reweighted(A, b, nF, nL, iters=6, eps=1e-3, tl=300):
    w = np.ones(nF)
    best = None
    for it in range(iters):
        sol, res = solve_l1(A, b, nF, nL, w, tl)
        if sol is None:
            print("LP failed", res.message); break
        c, L = sol
        supp = np.abs(c) > 1e-7
        print(f"  iter {it}: support {supp.sum()}  l1 {np.abs(c).sum():.4f}", flush=True)
        if best is None or supp.sum() < best[0]:
            best = (supp.sum(), c.copy(), L.copy())
        w = 1.0 / (np.abs(c) + eps)
    return best


def exact_check(d, F, c, L, ntest=20000, seed=1):
    """Floating check on random points plus all-tie structured points."""
    rng = np.random.default_rng(seed)
    P = pairs(d)
    X = rng.normal(size=(ntest, d))
    # add points with ties
    T = rng.integers(0, 3, size=(ntest, d)).astype(float)
    X = np.vstack([X, T])
    M = np.stack([np.maximum(X[:, a], X[:, b]) for a, b in P], 1)
    val = np.abs(M @ F.T) @ c + M @ L[:len(P)] + (X @ L[len(P):] if len(L) > len(P) else 0)
    return np.abs(val - X.max(1)).max()


if __name__ == "__main__":
    d = int(sys.argv[1]); kinds = sys.argv[2] if len(sys.argv) > 2 else "24"
    F = dictionary(d, kinds)
    perms = list(itertools.permutations(range(d)))
    A, b, nF, nL = build_system(d, F, perms)
    print(f"d={d} forms={nF} rows={A.shape[0]} nnz={A.nnz}", flush=True)
    best = reweighted(A, b, nF, nL)
    if best:
        n, c, L = best
        keep = np.abs(c) > 1e-7
        print("best support", n, "-> w2 <=", n + 2, " check err", exact_check(d, F[keep], c[keep], L))

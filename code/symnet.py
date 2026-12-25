"""Symmetric version: impose invariance under a permutation group G of the inputs.
Variables = G-orbits of forms (and of L-terms).  Constraints only on chamber
representatives modulo G.  Gate count = sum of orbit sizes over the support."""
import itertools, sys, time
import numpy as np
from scipy.optimize import linprog
from scipy import sparse
from maxnet import pairs, dictionary, exact_check


def group(d, kind):
    rot = [tuple((i + s) % d for i in range(d)) for s in range(d)]
    if kind == "cyc":
        return rot
    if kind == "dih":
        ref = [tuple((s - i) % d for i in range(d)) for s in range(d)]
        return rot + ref
    if kind == "inv":     # (01)(23)(45)...
        return [tuple(range(d)), tuple(i ^ 1 if (i ^ 1) < d else i for i in range(d))]
    if kind == "half":    # i -> i + d/2
        return [tuple(range(d)), tuple((i + d // 2) % d for i in range(d))]
    if kind == "third":   # i -> i + d/3
        return [tuple((i + s * (d // 3)) % d for i in range(d)) for s in range(3)]
    if kind == "triv":
        return [tuple(range(d))]
    raise ValueError(kind)


def act_pair_index(d, g):
    P = pairs(d); idx = {p: i for i, p in enumerate(P)}
    return np.array([idx[tuple(sorted((g[a], g[b])))] for a, b in P])


def form_orbits(d, F, G):
    """Return list of orbits (arrays of row indices in a canonical form table)."""
    # canonical key for |F|: F up to sign
    def key(v):
        v = tuple(v); w = tuple(-x for x in v)
        return max(v, w)
    acts = [act_pair_index(d, g) for g in G]
    table = {}
    orbits = []
    for v in F:
        k = key(v)
        if k in table:
            continue
        orb = []
        for a in acts:
            w = np.zeros_like(v); w[a] = v
            kw = key(w)
            if kw not in table:
                table[kw] = len(orbits); orb.append(np.array(kw))
        orbits.append(orb)
    return orbits


def chamber_reps(d, G):
    seen = set(); reps = []
    for pi in itertools.permutations(range(d)):
        if pi in seen:
            continue
        reps.append(pi)
        for g in G:
            seen.add(tuple(g[v] for v in pi))
    return reps


def build(d, orbits, Lorbits, reps):
    # flatten forms
    allF = np.array([v for orb in orbits for v in orb])
    owner = np.array([o for o, orb in enumerate(orbits) for _ in orb])
    nO = len(orbits); nLO = len(Lorbits)
    P = pairs(d)
    rows, cols, vals, rhs = [], [], [], []
    r0 = 0
    for pi in reps:
        pos = np.empty(d, int); pos[list(pi)] = np.arange(d)
        mp = np.array([min(pos[a], pos[b]) for a, b in P])
        A = np.zeros((len(P), d), np.int64); A[np.arange(len(P)), mp] = 1
        V = allF @ A
        S = np.cumsum(V, 1)[:, :-1]
        nonneg = (S >= 0).all(1); nonpos = (S <= 0).all(1)
        sgn = np.where(nonneg, 1, np.where(nonpos, -1, 0))
        # linear rows: sum over forms in orbit
        lin = np.zeros((d, nO))
        nz = sgn != 0
        np.add.at(lin.T, owner[nz], (V[nz] * sgn[nz, None]))
        Llin = np.zeros((d, nLO))
        for j, orb in enumerate(Lorbits):
            for (a, b) in orb:      # a==b means x_a
                Llin[pos[a] if a == b else min(pos[a], pos[b]), j] += 1
        blk = np.hstack([lin, Llin])
        rr, cc = np.nonzero(blk)
        rows += list(r0 + rr); cols += list(cc); vals += list(blk[rr, cc])
        rhs += [1] + [0] * (d - 1); r0 += d
        ck = np.nonzero(sgn == 0)[0]
        if len(ck):
            Sc = S[ck]; g = np.gcd.reduce(np.abs(Sc), 1); Sn = Sc // g[:, None]
            s = np.sign(Sn[np.arange(len(ck)), (Sn != 0).argmax(1)]); Sn *= s[:, None]
            keys, inv = np.unique(Sn, axis=0, return_inverse=True); inv = inv.ravel()
            M = sparse.coo_matrix((g.astype(float), (inv, owner[ck])), shape=(len(keys), nO)).tocsr()
            M.sum_duplicates(); M = M.tocoo()
            rows += list(r0 + M.row); cols += list(M.col); vals += list(M.data)
            rhs += [0] * len(keys); r0 += len(keys)
    A = sparse.csr_matrix((vals, (rows, cols)), shape=(r0, nO + nLO))
    return A, np.array(rhs, float)


def L_orbits(d, G):
    items = [(a, b) for a in range(d) for b in range(a, d)]
    seen = set(); orbs = []
    for it in items:
        if it in seen:
            continue
        orb = []
        for g in G:
            j = tuple(sorted((g[it[0]], g[it[1]])))
            if j not in seen:
                seen.add(j); orb.append(j)
        orbs.append(orb)
    return orbs


def lp(A, b, nO, nLO, w, tl):
    Aeq = sparse.hstack([A[:, :nO], -A[:, :nO], A[:, nO:], -A[:, nO:]]).tocsr()
    cost = np.concatenate([w, w, 1e-6 * np.ones(2 * nLO)])
    res = linprog(cost, A_eq=Aeq, b_eq=b, bounds=(0, None), method="highs",
                  options={"time_limit": tl})
    if res.status != 0:
        return None, res
    x = res.x
    return (x[:nO] - x[nO:2 * nO], x[2 * nO:2 * nO + nLO] - x[2 * nO + nLO:]), res


def run(d, kind, kinds="24", iters=5, tl=250, allowed=None):
    t0 = time.time()
    G = group(d, kind)
    F = dictionary(d, kinds, allowed)
    orbits = form_orbits(d, F, G)
    Lorb = L_orbits(d, G)
    reps = chamber_reps(d, G)
    A, b = build(d, orbits, Lorb, reps)
    sizes = np.array([len(o) for o in orbits], float)
    print(f"d={d} G={kind} forms={len(F)} orbits={len(orbits)} chambers={len(reps)} rows={A.shape[0]} nnz={A.nnz} build {time.time()-t0:.1f}s", flush=True)
    w = sizes.copy(); best = None
    for it in range(iters):
        sol, res = lp(A, b, len(orbits), len(Lorb), w, tl)
        if sol is None:
            print("  infeasible/failed:", res.message); return None
        c, L = sol
        supp = np.abs(c) > 1e-7
        gates = int(sizes[supp].sum())
        print(f"  iter {it}: orbits {supp.sum()} gates {gates}  ({time.time()-t0:.0f}s)", flush=True)
        if best is None or gates < best[0]:
            best = (gates, c.copy(), L.copy())
        w = sizes / (np.abs(c) + 1e-3)
    gates, c, L = best
    # expand and check
    Fl = []; cl = []
    for o, orb in enumerate(orbits):
        if abs(c[o]) > 1e-7:
            Fl += orb; cl += [c[o]] * len(orb)
    Lfull = np.zeros(len(pairs(d)) + d); idx = {p: i for i, p in enumerate(pairs(d))}
    for j, orb in enumerate(Lorb):
        for (a, bb) in orb:
            Lfull[len(pairs(d)) + a if a == bb else idx[(a, bb)]] += L[j]
    err = exact_check(d, np.array(Fl), np.array(cl), Lfull)
    print(f"RESULT d={d} G={kind} gates={gates} w2<={gates+2} check_err={err:.2e}", flush=True)
    return best


if __name__ == "__main__":
    run(int(sys.argv[1]), sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else "24")

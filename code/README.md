# Code

Run every script from this directory. Data files are loaded by relative path.

## Exact constructions

The searches look for identities of the form max_d = L + Σ_k c_k |F_k|. Each F_k is an integer combination of pairwise maxima m_ab = max(x_a, x_b). In a network, each |F_k| costs one second-layer neuron, and L costs two.

| File | Purpose |
|---|---|
| `maxnet.py` | LP search for such identities. Exactness is imposed chamber by chamber: on each ordering cone the \|·\| terms must cancel hyperplane by hyperplane. |
| `symnet.py` | Same search with invariance under a permutation group imposed (`triv`, `cyc`, `dih`, `inv`, `half`, `third`). |
| `milpnet.py` | MILP version that minimizes the number of gates. Writes `milp_<d>_<tag>.npy` (forms) and `milpc_<d>_<tag>.npy` (coefficients). |
| `verify.py` | Exact rational verification on all d! chambers. Usage: `python3 verify.py <d> <tag>`. |
| `build_net.py` | Turns a verified identity into explicit zero-bias network weights. |

Stored results:
- `milp[c]_5_triv_24.npy`: the d = 5 identity, 6 gates. `verify.py 5 triv_24` prints `PASS`.
- `net_5_triv_24.npz`: the corresponding network, max_5(x) = w3 · relu(W2 · relu(W1 x)). W1 is 16×5, W2 is 8×16, w3 has length 8, so the widths are (16, 8).
- `milp[c]_6_dih_24.npy`: the d = 6 identity, 39 gates plus L, so w₂ = 41. `verify.py 6 dih_24` prints `PASS`.

## Proof checks

| File | What it proves |
|---|---|
| `verify_L.py` | The finite identity (★) behind the local statement (L) of `notes/superlinear.md` §10: for every star and every reduced additive neuron on 5 elements, content = Σ_π κ(sign pattern)·\|pivot\|. It checks all 1701 faces of the resonance arrangement exactly, and certifies the face list complete with Zaslavsky's formula on all 117 flats. Prints `PASS` in about 35 s. |
| `verify_max4_stars.py` | The star identity for max_4 of `notes/superlinear.md` §16.3: 4 max_4 − Σx = (2/3) Σ_{e≠c} σ(Σ_{a∉{e,c}} σ(x_a−x_e) − σ(x_c−x_e)) − (1/3) Σ_{matchings} \|x_a+x_b−x_c−x_d\|. Exact check on every ray of the arrangement of all kink hyperplanes. Prints `PASS` instantly. |
| `verify_matching_tropline.py` | The level-4 identity of `notes/superlinear.md` §16.5: four braid-star neurons plus one-hidden-layer terms give max(0, x₀+x₁−x₂−x₃, x₀+x₂−x₁−x₃), a tropical line with no kink on a star hyperplane. Exact check on every ray of the arrangement of all kink hyperplanes. Prints `PASS` instantly. |

## Sanity checks of the theory

These are checks, not proofs.

| File | What it checks |
|---|---|
| `stratacheck.py` | On the (16,8) network, at points of L_T, at least μ(max_{\|T\|}) of the G_k should vanish, and some G_k should be positive. Observed minima: 2, 6, 6 for \|T\| = 3, 4, 5. Predicted: ≥ 1, 1, 2. |
| `comb.py` | The counting step in the first (jump-based) proof of μ(max₅) ≥ 2. For d ≥ 5 every hyperplane x_a = x_b is usable, whatever the two excluded pairs are. For d = 4 the exclusion {01, 23} kills all of them, which matches the identity for max_4. |
| `flatcheck.py` | The Strassen-style flattening from `notes/w2_lower_bound.md`. It holds at nondegenerate points, but degenerate terms occur on 26 of 30 strata, which is why that approach fails. |

## Inconclusive numerics (kept for the record)

| File | What it was |
|---|---|
| `absfit.py`, `sweep.log` | Gradient fits of max_d = h + Σ_{k≤m} c_k \|g_k\|. Needs `torch`. At d = 4, m = 1 it reaches small error. For d ≥ 5 no fit reaches zero error, which proves nothing. |
| `absmilp.py`, `regmilp.py`, `abs_4_1_diff.npy`, `reg_4_*.npy` | Exact MILP feasibility tests with fixed hinge dictionaries. They are calibrated on d = 4. At d = 5, m = 2 they time out. |

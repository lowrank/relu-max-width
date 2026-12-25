# Second-layer width of exact two-hidden-layer ReLU networks for the maximum

**Status:** working draft, not peer reviewed. Write-up: [`paper/main.pdf`](paper/main.pdf), source in [`paper/main.tex`](paper/main.tex).

**Lean:** the main bounds for networks exact on ℝ^d are formalized in Lean 4/Mathlib, in [Palomar](https://palomar-registry.org/) format, with no `sorry` and only the standard axioms (see [Lean formalization](#lean-formalization)). `width_lower_half` proves w₂ ≥ ⌈d/2⌉ for every two-hidden-layer network that computes max_d exactly on ℝ^d, whatever w₁ is, and `mu_maxd_half` proves μ(max_d) ≥ ⌈d/2⌉ − 1. Not formalized: the extension to networks exact only near a diagonal point or with skip connections (paper, Theorem 1.2), and paper §6.

## Question

A two-hidden-layer ReLU network computes

N(x) = c₀ + Σ_{k=1}^{w₂} c_k σ(g_k(x)), where each g_k is a one-hidden-layer function and the g_k share w₁ first-layer neurons.

Two hidden layers suffice to compute max_d(x) = max{x₁,…,x_d} exactly:
- Brunck–Hertrich–Rueß–Stade–Yehudayoff 2026 show this.
- The explicit caterpillar net of Zimmermann 2026 has w₁ = O(d²) and w₂ = 2^{O(d log d)}.

How large must the second hidden width w₂ be?
- The known lower bounds of Safran (COLT 2026) and Lu (2026) constrain the first width, or the largest width.
- Zimmermann (2026, §5) states that no growing lower bound on w₂ is known.

## Results

Let R₁ be the one-hidden-layer functions. Let μ(f) be the least m such that f = h + Σ_{k≤m} c_k |g_k| with h, g_k ∈ R₁. Write min_d(x) = −max_d(−x).

| Paper | Statement |
|---|---|
| **Theorem 1.1** | μ(max_d) ≥ ⌈d/2⌉ − 1 for every d ≥ 1, with equality for d ≤ 4. |
| **Theorem 1.2** | If a network equals max_d on an open set containing a diagonal point t·1 (e.g. on ℝ^d or on [0,1]^d), then w₂ ≥ ⌈d/2⌉, whatever w₁ is. With affine skip connections from the input and the first hidden layer, w₂ ≥ ⌈d/2⌉ − 1, which is attained for d = 3, 4. |
| **Theorem 1.3** | If max_d + min_d = 0 on a subspace V ≤ ℝ^d, then dim V ≤ ⌊d/2⌋. If max_d + min_d is linear on V, then dim V ≤ ⌊d/2⌋ + 1. Both are sharp. |

Proof idea:
1. **Parity.** Homogenize, so h and g_k have no biases. The odd part ½(g(x) − g(−x)) of a homogeneous one-hidden-layer function is linear.
2. **Common kernel.** So all g_k are even on the common kernel V of their odd parts, which has codimension ≤ m. There |g_k(x)| = |g_k(−x)|, so max_d(x) − max_d(−x) = max_d + min_d is linear on V.
3. **Simplex.** On V, max_d is the support function of P = conv{e_i restricted to V}. max_d + min_d = 0 means P = −P. A centrally symmetric polytope spanning an n-dimensional space has ≥ 2n vertices, and P has ≤ d. So d − m ≤ ⌊d/2⌋ + 1.

For networks, take the germ at t·1. Second-layer neurons that are active there contribute a linear odd part. If none is active, max_d + min_d = 0 on V and Theorem 1.3(i) gives w₂ ≥ ⌈d/2⌉. Otherwise the active neuron is one extra neuron on top of the ⌈d/2⌉ − 1 that vanish there.

**Limits (paper §6).**
- Every finitely supported linear test for membership in R₁ʰ only checks that the odd part is linear (Proposition 6.1).
- The symmetric-subspace lemma is sharp, so parity alone stops at ⌈d/2⌉ − 1.
- A representation attaining the bound for even d must have a rigid shape: a perfect matching, with odd parts spanning {s_A − s_B} (Proposition 6.3).
- Whether the bound is attained is open from d = 5 on (2 ≤ μ(max₅) ≤ 6). First even case: is μ(max₆) = 2?

We do not expect ⌈d/2⌉ to be sharp.

**Earlier approach (paper §7, formalized).** An antipodal-strata induction μ(max_{D+3}) ≥ μ(max_D) + 1 gave μ(max_d) ≥ ⌊(d+1)/3⌋ and w₂ ≥ ⌊(d+4)/3⌋. Theorem 1.1 is strictly better for d = 7 and every d ≥ 9. The d = 5 step proves a statement that Theorem 1.1 does not imply: max₅ is not pointwise selected from two homogeneous one-hidden-layer functions (Proposition 7.2).

## Comparison

| Source | Quantity | Setting | Bound |
|---|---|---|---|
| Safran, COLT 2026 (arXiv:2601.01417, Thm 2.1) | max(w₁, w₂) | exact on [0,1]^d | ≥ (1/8 − o(1)) d² |
| Lu 2026 (doi:10.5281/zenodo.22728502, Thm 2.13) | w₁ | exact on [0,1]^d | ≥ C(d,2) − ⌊4d/3⌋ |
| **this repo** (Thm 1.2) | **w₂** | exact on ℝ^d or on [0,1]^d | **≥ ⌈d/2⌉** |
| **this repo** (Thm 1.2) | **w₂** | same, with affine skip connections | **≥ ⌈d/2⌉ − 1** |
| Zimmermann 2026 (arXiv:2610.26795) | construction | all d | (O(d²), 2^{O(d log d)}) |
| Myrisiotis 2026 (arXiv:2610.04256) | construction | d ≤ 6 | (17, 41) |
| this repo, computer search | construction | d = 4, 5, 6 | (6, 3), (16, 8), w₂ = 41 |

Known values (networks exact on ℝ^d):
- d = 4: 2 ≤ w₂ ≤ 3
- d = 5: 3 ≤ w₂ ≤ 8
- d = 6: 3 ≤ w₂ ≤ 41

Is w₂(max_d) superlinear in d? Is it Ω(d²)? Two hidden layers of width d² suffice for arbitrarily good L²-approximation (Safran–Reichman–Valiant, SODA 2024). So Ω(d²) is the largest bound that an approximation-robust argument could give.

## Layout

| Path | Contents |
|---|---|
| `paper/` | LaTeX write-up (`main.tex`) and compiled `main.pdf` |
| `notes/sharper.md` | Working notes for the ⌈d/2⌉ bound and attempts to go beyond it |
| `notes/superlinear.md` | Working notes toward a superlinear bound: linear tests are exhausted, kink accounting, why covering counts stay linear |
| `notes/w2_linear_bound.md` | Markdown version of the earlier strata argument, with literature comparison |
| `notes/w2_theorem1.md` | First proof of μ(max₅) ≥ 2, via gradient jumps (superseded) |
| `notes/w2_lower_bound.md` | Exploration log: structural lemmas, a Strassen-style flattening attempt and why it fails |
| `code/` | Exact constructions, exact verification, sanity checks of the theory; see [`code/README.md`](code/README.md) |
| `Challenge.lean` | Palomar statement surface: definitions and advertised theorems, Mathlib only |
| `Solution.lean` | the same statements proved from `ReluMax/` (generated by `scripts/gen-solution.py`) |
| `ReluMax/`, `ReluMax.lean` | the Lean proof development |
| `comparator.json`, `formalization.yaml` | Palomar comparator configuration and metadata |
| `scripts/` | axiom audit, comparator replay, metadata and source checks |
| `.github/workflows/ci.yml` | CI: metadata, Lean build, axiom audit, comparator, Python checks, paper build |

## Lean formalization

Lean 4 with Mathlib, toolchain and Mathlib both `v4.35.0-rc2`. The project follows the [Palomar](https://palomar-registry.org/) layout:

- `Challenge.lean` is the statement surface to audit. It imports only Mathlib, states the definitions and the eight advertised theorems, and proves each with `sorry`.
- `Solution.lean` repeats the definitions and statements verbatim and proves each from the development in `ReluMax/`. It is generated from `Challenge.lean` by `scripts/gen-solution.py`, so the two cannot drift apart.
- `comparator.json` lists the advertised theorems. `lake comparator` checks that `Solution` proves exactly the statements of `Challenge`, replaying the proofs in Lean's kernel and in the independent NanoDa and con-ron kernels, with only `propext`, `Classical.choice` and `Quot.sound` allowed.
- `formalization.yaml` (v0.4) records the description, sources, scope, automation, fidelity and the alignment of each theorem with the paper.
- `scripts/Audit.lean` checks every declaration of `ReluMax/` and `Solution`, private helpers included, for nonstandard axioms.

```bash
lake exe cache get                                  # download prebuilt Mathlib
lake build                                          # ReluMax, Challenge (8 expected sorry warnings), Solution
lake env lean -DwarningAsError=true scripts/Audit.lean
ruby scripts/validate-formalization.rb              # Palomar metadata
python3 scripts/check-lean-sources.py               # Palomar source requirements
python3 scripts/gen-solution.py --check             # Solution.lean is up to date
./scripts/verify-comparator.sh                      # needs Linux and bubblewrap with unprivileged user namespaces
```

CI (`.github/workflows/ci.yml`) runs all of these on every push to `main` and every pull request, together with the Python checks below and a build of the paper.

### What is proved

Names refer to the `ReluMax` development. The six main results below, and `not_two_branch_max5` and `main_lemma` from §7, are also stated in `Challenge.lean` (namespace `ReluMaxWidth`, with the network theorems named `absRep_of_exact` and `width_lower_half`); these eight are the statements `lake comparator` checks.

Main results:

| Lean | Statement | Paper |
|---|---|---|
| `two_mul_finrank_le` | if `max x + min x = 0` on a subspace `V ≤ ℝ^d`, then `2 dim V ≤ d` | Theorem 1.3(i) |
| `finrank_le_of_maxd_odd` | if `max x + min x` is linear on `V`, then `dim V ≤ ⌊d/2⌋ + 1` | Theorem 1.3(ii) |
| `mu_maxd_half` | **`μ(max_d) ≥ ⌈d/2⌉ − 1`**: no representation with `m` terms when `2m + 3 ≤ d` | Theorem 1.1 |
| `mu_max3_max4_eq_one` | `μ(max₃) = μ(max₄) = 1`, i.e. equality in Theorem 1.1 for d = 3, 4 | Theorem 1.1 |
| `Net.absRep_of_exact` | a network exact on `ℝ^d` gives `μ(max_d) ≤ w₂ − 1` | Remark 5.1 |
| `Net.width_lower_half` | **`w₂ ≥ ⌈d/2⌉`** for every network computing `max_d` exactly on `ℝ^d`, whatever `w₁` is | Theorem 1.2 (on ℝ^d) |

Preliminaries:

| Lean | Statement | Paper |
|---|---|---|
| `R1h_parity` | the odd part `Φ z - Φ (-z)` of a homogeneous one-hidden-layer function is linear | §2.1 |
| `R1_germ`, `absRep_germ` | germs of `R1` functions and of `h + Σ c_k \|g_k\|` at any point | Lemma 2.3 |
| `AbsRep.absRepH` | homogenization (via the germ at `0`, no limits) | Lemma 2.2 |

Earlier approach (paper §7):

| Lean | Statement | Paper |
|---|---|---|
| `not_R1_near_zero_max3` | no `R1` function agrees with `max₃` near `0` (proof by parity) | Lemma 7.1 |
| `dense_forall_dotProduct_ne` | the complement of finitely many proper hyperplanes is dense | Proposition 7.2, Step 2 |
| `two_branch` | a continuous `F ∈ {0, -v ⬝ x}` on a convex set agrees there with an `R1h` function | Proposition 7.2, Step 3 |
| `not_two_branch_max5` | no `A, B ∈ R1h 5` with `max₅ x ∈ {A x, B x}` for all `x` | Proposition 7.2 |
| `mu_max5` | `μ(max₅) ≥ 2` | Remark 4.1 |
| `main_lemma` | `μ(max_D) > m` ⟹ `μ(max_d) > m + 1` for `d ≥ D + 3` | Lemma 7.3 |
| `mu_maxd_ge` | `μ(max_d) ≥ ⌊d/3⌋` | §7 (elementary form) |
| `mu_maxd_ge_of_five`, `mu_maxd_lower` | `μ(max_d) ≥ ⌊(d+1)/3⌋` for `d ≥ 3` | §7 |
| `Net.width_ge` | `w₂ ≥ ⌊d/3⌋ + 1` for networks exact on `ℝ^d` | §7 (elementary form) |
| `Net.width_ge_of_five`, `Net.width_lower` | `w₂ ≥ ⌊(d+4)/3⌋` for networks exact on `ℝ^d`, `d ≥ 3` | §7 |

### Definitions

| Lean | Meaning |
|---|---|
| `R1 n` | the span of the ridge functions `x ↦ relu (u ⬝ᵥ x + b)` on `Fin n → ℝ`, i.e. one-hidden-layer ReLU networks |
| `R1h n` | the bias-free version: the span of `x ↦ relu (u ⬝ᵥ x)` |
| `AbsRep f m` | `f = h + Σ_{k∈s} c_k \|g_k\|` with `h, g_k ∈ R1 n` and `#s ≤ m`; that is, `μ(f) ≤ m` |
| `maxd` | `x ↦ max_i x_i` on `Fin d → ℝ`, for `d ≠ 0` |
| `Net d w1 w2` | `eval x = c0 + Σ_k c_k relu(b_k + Σ_j B_kj relu(A_j ⬝ᵥ x + a_j))` |

`Challenge.lean` restates these definitions in the namespace `ReluMaxWidth`, with `netEval A a B b c c0` for the function computed by a network in place of the structure `Net`.

### Not yet formalized

- Theorem 1.2 for networks exact only near a diagonal point, and with affine skip connections.
- Paper §6 (annihilators of `R1h`, the shape of extremal representations).

### Module layout

| File | Contents |
|---|---|
| `ReluMax/Basic.lean` | `R1`, `R1h`, homogeneity, parity, continuity, affine composition, germs, extension from a neighbourhood of `0` |
| `ReluMax/AbsRep.lean` | `AbsRep`, germs of representations, homogenization |
| `ReluMax/Max.lean` | `maxd`, selection matrices, the triple-tie lemma |
| `ReluMax/MainLemma.lean` | the antipodal-strata lemma (paper Lemma 7.3) |
| `ReluMax/Bounds.lean` | restriction monotonicity and the strata induction (paper §7) |
| `ReluMax/Network.lean` | networks, `w₂ ≥ μ + 1` |
| `ReluMax/Examples.lean` | `μ(max₃) = μ(max₄) = 1` |
| `ReluMax/TheoremA.lean` | two-branch selection for d = 5 (paper Proposition 7.2) and the strata bounds |
| `ReluMax/Antipodal.lean` | the main results: symmetric subspaces have dimension `≤ d/2`, hence `μ(max_d) ≥ ⌈d/2⌉ − 1` and `w₂ ≥ ⌈d/2⌉` |

## Reproduce

```bash
cd paper && latexmk -pdf main.tex          # build the write-up
cd ../code
python3 verify.py 5 triv_24                # exact check of the d=5 identity on all 120 chambers
python3 verify.py 6 dih_24                 # exact check of the d=6 identity on all 720 chambers
python3 stratacheck.py                     # germ/strata predictions on the explicit (16,8) network
python3 comb.py                            # the counting step in the first (jump-based) proof of mu(max_5) >= 2
cd .. && lake exe cache get && lake build && lake env lean scripts/Audit.lean   # Lean proofs
```

Python requirements are in `requirements.txt`. `torch` is needed only by `code/absfit.py`.

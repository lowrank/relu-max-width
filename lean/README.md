# Lean 4 formalization

The paper's main bounds for networks exact on ℝ^d are formalized in Lean 4 with Mathlib (toolchain and Mathlib both `v4.35.0-rc2`): the symmetric-subspace lemma (Theorem 1.3), `μ(max_d) ≥ ⌈d/2⌉ − 1` (Theorem 1.1) and `w₂ ≥ ⌈d/2⌉` (Theorem 1.2 on ℝ^d). The earlier antipodal-strata results of paper §7 are formalized too. The development contains no `sorry` and no custom axioms. `AxiomAudit.lean` reports only `propext`, `Classical.choice` and `Quot.sound` for every headline theorem.

```bash
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build                # build ReluMax
lake env lean AxiomAudit.lean
```

## What is proved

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

## Definitions

| Lean | Meaning |
|---|---|
| `R1 n` | the span of the ridge functions `x ↦ relu (u ⬝ᵥ x + b)` on `Fin n → ℝ`, i.e. one-hidden-layer ReLU networks |
| `R1h n` | the bias-free version: the span of `x ↦ relu (u ⬝ᵥ x)` |
| `AbsRep f m` | `f = h + Σ_{k∈s} c_k \|g_k\|` with `h, g_k ∈ R1 n` and `#s ≤ m`; that is, `μ(f) ≤ m` |
| `maxd` | `x ↦ max_i x_i` on `Fin d → ℝ`, for `d ≠ 0` |
| `Net d w1 w2` | `eval x = c0 + Σ_k c_k relu(b_k + Σ_j B_kj relu(A_j ⬝ᵥ x + a_j))` |

## Not yet formalized

- Theorem 1.2 for networks exact only near a diagonal point, and with affine skip connections.
- Paper §6 (annihilators of `R1h`, the shape of extremal representations).

## Layout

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

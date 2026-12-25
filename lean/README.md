# Lean 4 formalization

Theorems A, B and C(a) of the paper are formalized in Lean 4 with Mathlib, together with the newer global antipodal bound `w₂ ≥ ⌈d/2⌉` (`notes/sharper.md` §0) (toolchain and Mathlib both `v4.35.0-rc2`). It contains no `sorry` and no custom axioms. `AxiomAudit.lean` reports only `propext`, `Classical.choice` and `Quot.sound` for every headline theorem.

```bash
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build                # build ReluMax
lake env lean AxiomAudit.lean
```

## What is proved

| Lean | Statement | Paper |
|---|---|---|
| `R1h_parity` | the odd part `Φ z - Φ (-z)` of a homogeneous one-hidden-layer function is linear | §2.1 |
| `R1_germ`, `absRep_germ` | germs of `R1` functions and of `h + Σ c_k \|g_k\|` at any point | Lemma 2.3 |
| `AbsRep.absRepH` | homogenization (via the germ at `0`, no limits) | Lemma 2.2 |
| `not_R1_near_zero_max3` | no `R1` function agrees with `max₃` near `0` (proof by parity) | Lemma 2.5 |
| `dense_forall_dotProduct_ne` | the complement of finitely many proper hyperplanes is dense | §3, Step 2 |
| `two_branch` | a continuous `F ∈ {0, -v ⬝ x}` on a convex set agrees there with an `R1h` function | §3, Step 3 |
| `not_two_branch_max5` | no `A, B ∈ R1h 5` with `max₅ x ∈ {A x, B x}` for all `x` | Proposition 3.1 |
| `mu_max5` | **`μ(max₅) ≥ 2`** | Theorem 1.1 |
| `main_lemma` | `μ(max_D) > m` ⟹ `μ(max_d) > m + 1` for `d ≥ D + 3` | Lemma 4.1 |
| `mu_maxd_ge` | `μ(max_d) ≥ ⌊d/3⌋` | Theorem 1.2 (elementary form) |
| `mu_maxd_ge_of_five` | if `μ(max₅) ≥ 2`, then `μ(max_d) ≥ ⌊(d+1)/3⌋` for `d ≥ 3` | Theorem 1.2 |
| `mu_maxd_lower` | **`μ(max_d) ≥ ⌊(d+1)/3⌋`** for `d ≥ 3` | Theorem 1.2 |
| `Net.absRep_of_exact` | a network exact on `ℝ^d` gives `μ(max_d) ≤ w₂ − 1` | Theorem 1.3(a) |
| `Net.width_ge` | **`w₂ ≥ ⌊d/3⌋ + 1`** for every network computing `max_d` exactly, whatever `w₁` is | Theorem 1.3(a), elementary form |
| `Net.width_ge_of_five` | if `μ(max₅) ≥ 2`, then `w₂ ≥ ⌊(d+4)/3⌋` for `d ≥ 3` | Theorem 1.3(a) |
| `Net.width_lower` | **`w₂ ≥ ⌊(d+4)/3⌋`** for every network computing `max_d` exactly on `ℝ^d`, `d ≥ 3`, whatever `w₁` is | Theorem 1.3(a) |
| `two_mul_finrank_le` | if `max x + min x = 0` on a subspace `V ≤ ℝ^d`, then `2 dim V ≤ d` | notes §0, key lemma |
| `finrank_le_of_maxd_odd` | if `max x + min x` is linear on `V`, then `dim V ≤ ⌊d/2⌋ + 1` | notes §0, key lemma |
| `mu_maxd_half` | **`μ(max_d) ≥ ⌈d/2⌉ − 1`**: no representation with `m` terms when `2m + 3 ≤ d` | notes §0 |
| `Net.width_lower_half` | **`w₂ ≥ ⌈d/2⌉`** for every network computing `max_d` exactly on `ℝ^d`, whatever `w₁` is | notes §0 |
| `mu_max3_max4_eq_one` | `μ(max₃) = μ(max₄) = 1` (sanity check that the definitions are not vacuous) | §3 |

## Definitions

| Lean | Meaning |
|---|---|
| `R1 n` | the span of the ridge functions `x ↦ relu (u ⬝ᵥ x + b)` on `Fin n → ℝ`, i.e. one-hidden-layer ReLU networks |
| `R1h n` | the bias-free version: the span of `x ↦ relu (u ⬝ᵥ x)` |
| `AbsRep f m` | `f = h + Σ_{k∈s} c_k \|g_k\|` with `h, g_k ∈ R1 n` and `#s ≤ m`; that is, `μ(f) ≤ m` |
| `maxd` | `x ↦ max_i x_i` on `Fin d → ℝ`, for `d ≠ 0` |
| `Net d w1 w2` | `eval x = c0 + Σ_k c_k relu(b_k + Σ_j B_kj relu(A_j ⬝ᵥ x + a_j))` |

## Not yet formalized

- Theorem 1.3(b): exact computation only near a diagonal point, and affine skip connections.

## Layout

| File | Contents |
|---|---|
| `ReluMax/Basic.lean` | `R1`, `R1h`, homogeneity, parity, continuity, affine composition, germs, extension from a neighbourhood of `0` |
| `ReluMax/AbsRep.lean` | `AbsRep`, germs of representations, homogenization |
| `ReluMax/Max.lean` | `maxd`, selection matrices, Lemma Y′ |
| `ReluMax/MainLemma.lean` | the antipodal-strata lemma |
| `ReluMax/Bounds.lean` | Theorem B: restriction monotonicity and the induction |
| `ReluMax/Network.lean` | networks and Theorem C |
| `ReluMax/Examples.lean` | `μ(max₃) = μ(max₄) = 1` |
| `ReluMax/TheoremA.lean` | Theorem A (density, two branches, free index, slice) and the unconditional Theorems B and C |
| `ReluMax/Antipodal.lean` | the global antipodal bound: symmetric subspaces have dimension `≤ d/2`, hence `μ(max_d) ≥ ⌈d/2⌉ − 1` and `w₂ ≥ ⌈d/2⌉` |

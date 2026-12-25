module

public import Mathlib

/-!
# Statements: the second hidden width of exact two-hidden-layer ReLU networks for the maximum

This file is the statement surface a reader audits. It imports only Mathlib. Each advertised
result appears here with `sorry`. `Solution.lean` proves the same statements from the
development in `ReluMax/`, and `lake comparator` checks that the two files state the same
theorems and that the proofs use only the standard axioms.

* `R1 n`: one-hidden-layer ReLU functions on `ℝⁿ` (all biases allowed).
* `R1h n`: the bias-free ones.
* `AbsRep f m`: `f = h + ∑_{k ∈ s} c_k |g_k|` with `h, g_k ∈ R1 n` and at most `m` terms, that
  is `μ(f) ≤ m` in the paper.
* `netEval`: the function computed by a ReLU network with two hidden layers of widths `w1`, `w2`.

Theorem numbers refer to the paper `paper/main.tex` in this repository.
-/

@[expose] public section

namespace ReluMaxWidth

open Finset Matrix Module

/-- The rectified linear unit `σ(t) = max(t, 0)`. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- One-hidden-layer ReLU functions on `ℝⁿ`: the span of the ridge functions
`x ↦ relu (u ⬝ᵥ x + b)`. Constants and linear functions belong to it. -/
def R1 (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun p : (Fin n → ℝ) × ℝ => fun x => relu (p.1 ⬝ᵥ x + p.2))

/-- Bias-free one-hidden-layer ReLU functions on `ℝⁿ`: the span of `x ↦ relu (u ⬝ᵥ x)`. -/
def R1h (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun u : Fin n → ℝ => fun x => relu (u ⬝ᵥ x))

/-- `μ(f) ≤ m`: `f = h + ∑_{k ∈ s} c k * |g k|` with `h` and every `g k` in `R1 n`, and
`#s ≤ m`. -/
def AbsRep {n : ℕ} (f : (Fin n → ℝ) → ℝ) (m : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → (Fin n → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ),
    s.card ≤ m ∧ h ∈ R1 n ∧ (∀ k, g k ∈ R1 n) ∧ ∀ x, f x = h x + ∑ k ∈ s, c k * |g k x|

/-- `max_d(x) = max {x₀, …, x_{d-1}}` on `ℝ^d`, for `d ≠ 0`. -/
noncomputable def maxd {d : ℕ} [NeZero d] (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- The function computed by a ReLU network on `ℝⁿ` with two hidden layers of widths `w1` and
`w2`: first-layer weights `A` and biases `a`, second-layer weights `B` and biases `b`, output
weights `c` and output bias `c0`. -/
noncomputable def netEval {n w1 w2 : ℕ} (A : Matrix (Fin w1) (Fin n) ℝ) (a : Fin w1 → ℝ)
    (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ) (c0 : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  c0 + ∑ k, c k * relu (b k + ∑ j, B k j * relu (A j ⬝ᵥ x + a j))

/-- Theorem 1.3(i). If `max_d x + min_d x = 0` on a subspace `V` of `ℝ^d`, that is
`max_d x = max_d (-x)` for `x ∈ V`, then `dim V ≤ ⌊d/2⌋`. -/
theorem two_mul_finrank_le {d : ℕ} [NeZero d] (V : Submodule ℝ (Fin d → ℝ))
    (hV : ∀ x ∈ V, maxd x = maxd (-x)) : 2 * finrank ℝ V ≤ d := by
  sorry

/-- Theorem 1.3(ii). If `max_d x + min_d x` is linear on a subspace `V` of `ℝ^d`, then
`dim V ≤ ⌊d/2⌋ + 1`. -/
theorem finrank_le_of_maxd_odd {d : ℕ} [NeZero d] (V : Submodule ℝ (Fin d → ℝ))
    (w : Fin d → ℝ) (hV : ∀ x ∈ V, maxd x - maxd (-x) = w ⬝ᵥ x) :
    finrank ℝ V ≤ d / 2 + 1 := by
  sorry

/-- Theorem 1.1. `μ(max_d) ≥ ⌈d/2⌉ - 1`: `max_d` has no representation with `m` absolute
values when `2m + 3 ≤ d`. -/
theorem mu_maxd_half {d m : ℕ} [NeZero d] (hm : 2 * m + 3 ≤ d) :
    ¬ AbsRep (maxd (d := d)) m := by
  sorry

/-- Equality in Theorem 1.1 for `d = 3, 4`: `μ(max₃) = μ(max₄) = 1`. -/
theorem mu_max3_max4_eq_one :
    AbsRep (maxd (d := 3)) 1 ∧ ¬ AbsRep (maxd (d := 3)) 0 ∧
    AbsRep (maxd (d := 4)) 1 ∧ ¬ AbsRep (maxd (d := 4)) 0 := by
  sorry

/-- Remark 5.1. A two-hidden-layer network that computes `max_d` exactly on `ℝ^d` gives
`μ(max_d) ≤ w2 - 1`. -/
theorem absRep_of_exact {d w1 w2 : ℕ} [NeZero d] (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ)
    (c0 : ℝ) (hN : ∀ x, netEval A a B b c c0 x = maxd x) :
    AbsRep (maxd (d := d)) (w2 - 1) := by
  sorry

/-- Theorem 1.2 for networks exact on `ℝ^d`. A two-hidden-layer network that computes `max_d`
exactly on `ℝ^d` has second hidden width `w2 ≥ ⌈d/2⌉`, whatever the first width `w1` is. -/
theorem width_lower_half {d w1 w2 : ℕ} [NeZero d] (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ)
    (c0 : ℝ) (hN : ∀ x, netEval A a B b c c0 x = maxd x) :
    (d + 1) / 2 ≤ w2 := by
  sorry

/-- Proposition 7.2. There are no bias-free one-hidden-layer functions `A, B` on `ℝ⁵` with
`max₅ x ∈ {A x, B x}` for every `x`. -/
theorem not_two_branch_max5 {A B : (Fin 5 → ℝ) → ℝ} (hA : A ∈ R1h 5) (hB : B ∈ R1h 5)
    (hmax : ∀ x, maxd x = A x ∨ maxd x = B x) : False := by
  sorry

/-- Lemma 7.3. If `μ(max_D) > m`, then `μ(max_d) > m + 1` for every `d ≥ D + 3`. -/
theorem main_lemma {D m : ℕ} [NeZero D] (hD : ¬ AbsRep (maxd (d := D)) m)
    {d : ℕ} [NeZero d] (hd : D + 3 ≤ d) : ¬ AbsRep (maxd (d := d)) (m + 1) := by
  sorry

end ReluMaxWidth

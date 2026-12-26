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
* `netEval`: the function computed by a ReLU network with two hidden layers of widths `w1`, `w2`;
  `netEvalSkip`: the same with affine skip connections from the input and the first hidden layer;
  `netEvalBraid`: with affine skip connections from the input into every second-layer neuron as
  well.
* `IsBraid A`: every first-layer weight vector is a multiple of some `e_a - e_b`.

Theorem numbers refer to the paper `paper/main.tex` in this repository; the last two theorems
are from the companion note `notes/note.tex`.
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

/-- The same network with affine skip connections: the first-layer outputs, weighted by `s`, and
the linear function `l ⬝ᵥ x` of the input are added to the output. -/
noncomputable def netEvalSkip {n w1 w2 : ℕ} (A : Matrix (Fin w1) (Fin n) ℝ) (a : Fin w1 → ℝ)
    (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ) (c0 : ℝ)
    (s : Fin w1 → ℝ) (l : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  netEval A a B b c c0 x + (∑ j, s j * relu (A j ⬝ᵥ x + a j) + l ⬝ᵥ x)

/-- The network of Definition 6.1: affine skip connections from the input into every
second-layer neuron (`L k ⬝ᵥ x`) and into the output (`l ⬝ᵥ x`), and from the first hidden
layer into the output (weights `s`). -/
noncomputable def netEvalBraid {n w1 w2 : ℕ} (A : Matrix (Fin w1) (Fin n) ℝ) (a : Fin w1 → ℝ)
    (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (L : Matrix (Fin w2) (Fin n) ℝ)
    (c : Fin w2 → ℝ) (c0 : ℝ) (s : Fin w1 → ℝ) (l : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  c0 + ∑ k, c k * relu (b k + ∑ j, B k j * relu (A j ⬝ᵥ x + a j) + L k ⬝ᵥ x) +
    (∑ j, s j * relu (A j ⬝ᵥ x + a j) + l ⬝ᵥ x)

/-- A braid first layer: every first-layer weight vector is a multiple of `e_a - e_b` for some
`a ≠ b`. -/
def IsBraid {n w1 : ℕ} (A : Matrix (Fin w1) (Fin n) ℝ) : Prop :=
  ∀ j, ∃ a b : Fin n, a ≠ b ∧ ∃ t : ℝ, A j = t • (Pi.single a 1 - Pi.single b 1)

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

/-- Theorem 1.3, sharpness (Example 3.1). Both bounds are attained: some subspace of dimension
`⌊d/2⌋` has `max_d x = max_d (-x)` on it, and some subspace of dimension `⌊d/2⌋ + 1` has
`max_d x - max_d (-x)` linear on it. -/
theorem finrank_sharp {d : ℕ} [NeZero d] :
    (∃ V : Submodule ℝ (Fin d → ℝ), finrank ℝ V = d / 2 ∧ ∀ x ∈ V, maxd x = maxd (-x)) ∧
    ∃ (V : Submodule ℝ (Fin d → ℝ)) (w : Fin d → ℝ), finrank ℝ V = d / 2 + 1 ∧
      ∀ x ∈ V, maxd x - maxd (-x) = w ⬝ᵥ x := by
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

/-- Equality in Theorem 1.1 for `d = 1, 2`: `μ(max₁) = μ(max₂) = 0`. -/
theorem mu_max1_max2_eq_zero :
    AbsRep (maxd (d := 1)) 0 ∧ AbsRep (maxd (d := 2)) 0 := by
  sorry

/-- Remark 5.1. A two-hidden-layer network that computes `max_d` exactly on `ℝ^d` gives
`μ(max_d) ≤ w2 - 1`. -/
theorem absRep_of_exact {d w1 w2 : ℕ} [NeZero d] (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ)
    (c0 : ℝ) (hN : ∀ x, netEval A a B b c c0 x = maxd x) :
    AbsRep (maxd (d := d)) (w2 - 1) := by
  sorry

/-- Theorem 1.2 for networks exact on `ℝ^d`, proved through `μ` (Remark 5.1). A two-hidden-layer
network that computes `max_d` exactly on `ℝ^d` has second hidden width `w2 ≥ ⌈d/2⌉`. -/
theorem width_lower_half {d w1 w2 : ℕ} [NeZero d] (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ)
    (c0 : ℝ) (hN : ∀ x, netEval A a B b c c0 x = maxd x) :
    (d + 1) / 2 ≤ w2 := by
  sorry

/-- Theorem 1.2. A two-hidden-layer network that computes `max_d` exactly on an open set `U`
containing a diagonal point `(t, …, t)` has second hidden width `w2 ≥ ⌈d/2⌉`, whatever the first
width `w1` is. -/
theorem width_lower_half_local {d w1 w2 : ℕ} [NeZero d] (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ)
    (c0 : ℝ) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (t : ℝ) (ht : (fun _ => t) ∈ U)
    (hN : ∀ x ∈ U, netEval A a B b c c0 x = maxd x) :
    (d + 1) / 2 ≤ w2 := by
  sorry

/-- Theorem 1.2, skip connections. With affine skip connections from the input and from the
first hidden layer, a network that computes `max_d` exactly on an open set containing a diagonal
point has `w2 ≥ ⌈d/2⌉ - 1`. -/
theorem width_lower_skip {d w1 w2 : ℕ} [NeZero d] (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (c : Fin w2 → ℝ)
    (c0 : ℝ) (s : Fin w1 → ℝ) (l : Fin d → ℝ) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (t : ℝ)
    (ht : (fun _ => t) ∈ U) (hN : ∀ x ∈ U, netEvalSkip A a B b c c0 s l x = maxd x) :
    (d + 1) / 2 ≤ w2 + 1 := by
  sorry

/-- Theorem 1.2, sharpness of the skip bound. For `d = 3, 4` a network with skip connections and
a single second-layer neuron computes `max_d` exactly on `ℝ^d`. -/
theorem width_skip_sharp :
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) (B : Matrix (Fin 1) (Fin 3) ℝ)
      (b : Fin 1 → ℝ) (c : Fin 1 → ℝ) (c0 : ℝ) (s : Fin 3 → ℝ) (l : Fin 3 → ℝ),
      ∀ x, netEvalSkip A a B b c c0 s l x = maxd x) ∧
    (∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) (B : Matrix (Fin 1) (Fin 4) ℝ)
      (b : Fin 1 → ℝ) (c : Fin 1 → ℝ) (c0 : ℝ) (s : Fin 4 → ℝ) (l : Fin 4 → ℝ),
      ∀ x, netEvalSkip A a B b c c0 s l x = maxd x) := by
  sorry

/-- Theorem 6.2. A braid network (a braid first layer, with the affine skip connections of
`netEvalBraid`) that computes `max_d` exactly on an open set containing a diagonal point has
`d (d - 1) ≤ 16720 w2`, for `d ≥ 5`. -/
theorem braid_width {d w1 w2 : ℕ} [NeZero d] (hd : 5 ≤ d) (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ)
    (L : Matrix (Fin w2) (Fin d) ℝ) (c : Fin w2 → ℝ) (c0 : ℝ) (s : Fin w1 → ℝ) (l : Fin d → ℝ)
    (hA : IsBraid A) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (t : ℝ) (ht : (fun _ => t) ∈ U)
    (hN : ∀ x ∈ U, netEvalBraid A a B b L c c0 s l x = maxd x) :
    d * (d - 1) ≤ 16720 * w2 := by
  sorry

/-- Companion note `notes/note.tex`, Proposition 2.2. There are no bias-free one-hidden-layer
functions `A, B` on `ℝ⁵` with `max₅ x ∈ {A x, B x}` for every `x`. -/
theorem not_two_branch_max5 {A B : (Fin 5 → ℝ) → ℝ} (hA : A ∈ R1h 5) (hB : B ∈ R1h 5)
    (hmax : ∀ x, maxd x = A x ∨ maxd x = B x) : False := by
  sorry

/-- Companion note `notes/note.tex`, Lemma 2.3. If `μ(max_D) > m`, then `μ(max_d) > m + 1` for
every `d ≥ D + 3`. -/
theorem main_lemma {D m : ℕ} [NeZero D] (hD : ¬ AbsRep (maxd (d := D)) m)
    {d : ℕ} [NeZero d] (hd : D + 3 ≤ d) : ¬ AbsRep (maxd (d := d)) (m + 1) := by
  sorry

end ReluMaxWidth

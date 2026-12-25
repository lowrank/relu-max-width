module

public import ReluMax.MainLemma

@[expose] public section

/-!
# Lower bounds on `μ(max_d)` (Theorem B)

* `mu_max3`: `μ(max₃) ≥ 1`.
* `AbsRep.maxd_mono`: `μ(max_s) ≤ μ(max_d)` for `s ≤ d`.
* `mu_maxd_ge`: `μ(max_d) ≥ ⌊d/3⌋`, i.e. `¬ AbsRep max_d m` whenever `3 (m + 1) ≤ d`.
* `mu_maxd_ge_of_five`: assuming `μ(max₅) ≥ 2` (Theorem A, not yet formalized),
  `μ(max_d) ≥ ⌊(d+1)/3⌋` for `d ≥ 3`.
-/

open Finset Filter Topology Matrix

namespace ReluMax

/-- `μ(max₃) ≥ 1`: `max₃` is not a one-hidden-layer function. -/
theorem mu_max3 : ¬ AbsRep (maxd (d := 3)) 0 := by
  rintro ⟨s, c, g, h, hs, hh, hg, e⟩
  have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
  subst hs0
  exact not_R1_near_zero_max3 hh (Eventually.of_forall fun y => by simp [e y])

/-- Duplicate the first coordinate: `ℝ^s → ℝ^d`, `y ↦ (y₀, …, y_{s-1}, y₀, …, y₀)`. -/
def dupSel (s d : ℕ) [NeZero s] : Fin d → Option (Fin s) :=
  fun i => if h : i.val < s then some ⟨i.val, h⟩ else some 0

lemma maxd_dup {s d : ℕ} [NeZero s] [NeZero d] (hsd : s ≤ d) (y : Fin s → ℝ) :
    maxd (selMat (dupSel s d) *ᵥ y) = maxd y := by
  obtain ⟨j0, hj0⟩ := exists_eq_maxd y
  apply maxd_eq_of
  · intro i
    simp only [selMat_mulVec, dupSel]
    by_cases hi : i.val < s
    · simp only [hi, dite_true, Option.elim_some]; exact le_maxd y _
    · simp only [hi, dite_false, Option.elim_some]; exact le_maxd y _
  · refine ⟨⟨j0.val, by omega⟩, ?_⟩
    simp only [selMat_mulVec, dupSel, j0.isLt, dite_true, Option.elim_some, Fin.eta]
    exact hj0

/-- Restriction: `μ(max_s) ≤ μ(max_d)` for `s ≤ d`. -/
theorem AbsRep.maxd_mono {s d : ℕ} [NeZero s] [NeZero d] (hsd : s ≤ d) {m : ℕ}
    (h : AbsRep (maxd (d := d)) m) : AbsRep (maxd (d := s)) m := by
  obtain ⟨S, c, g, h0, hS, hh, hg, e⟩ := h
  refine ⟨S, c, fun k y => g k (0 + selMat (dupSel s d) *ᵥ y),
    fun y => h0 (0 + selMat (dupSel s d) *ᵥ y), hS, R1_comp_affine hh _ 0,
    fun k => R1_comp_affine (hg k) _ 0, fun y => ?_⟩
  rw [← e, zero_add, maxd_dup hsd]

/-- **Theorem B (elementary form).** `μ(max_d) ≥ ⌊d/3⌋`: no representation with `m` absolute
values exists when `3 (m + 1) ≤ d`. -/
theorem mu_maxd_ge {d : ℕ} [NeZero d] {m : ℕ} (hm : 3 * (m + 1) ≤ d) :
    ¬ AbsRep (maxd (d := d)) m := by
  induction m generalizing d with
  | zero =>
    intro h
    exact mu_max3 (h.maxd_mono (by omega))
  | succ m ih =>
    have : NeZero (d - 3) := ⟨by omega⟩
    have h1 : ¬ AbsRep (maxd (d := d - 3)) m := ih (by omega)
    exact main_lemma h1 (by omega)

/-- **Theorem B.** Assuming `μ(max₅) ≥ 2` (Theorem A of the paper, not yet formalized),
`μ(max_d) ≥ ⌊(d+1)/3⌋` for every `d ≥ 3`. -/
theorem mu_maxd_ge_of_five (hA : ¬ AbsRep (maxd (d := 5)) 1) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {m : ℕ} (hm : 3 * m + 2 ≤ d) : ¬ AbsRep (maxd (d := d)) m := by
  induction m generalizing d with
  | zero =>
    intro h
    exact mu_max3 (h.maxd_mono hd)
  | succ m ih =>
    rcases m with _ | m
    · intro h
      exact hA (h.maxd_mono (by omega))
    · have : NeZero (d - 3) := ⟨by omega⟩
      have h1 : ¬ AbsRep (maxd (d := d - 3)) (m + 1) := ih (by omega) (by omega)
      exact main_lemma h1 (by omega)

end ReluMax

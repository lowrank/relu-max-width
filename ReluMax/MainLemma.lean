module

public import ReluMax.Max

@[expose] public section

/-!
# The antipodal-strata lemma

**Main Lemma.** If `μ(max_D) > m`, then `μ(max_d) > m + 1` for every `d ≥ D + 3`.

Take `T` = the first `D` coordinates.
1. (Germs) Every `g k` vanishes at every point `q` whose top tie is `T` (in the normalized form
   `q_i = 0` on `T`, `q_j ≤ -1/2` off `T`). Otherwise the germ at `q`, restricted to `ℝ^T`,
   would represent `max_D` with at most `m` terms.
2. (Parity) On the antipodal set, `g k x = g k x - g k (-x)` is linear, so `max_d` agrees with a
   one-hidden-layer function there.
3. On a chart of the antipodal stratum around a triple tie of the free coordinates `D, D+1, D+2`,
   this contradicts Lemma Y′.
-/

open Finset Filter Topology Matrix

namespace ReluMax

/-- Copy `ℝ^D` into the first `D` coordinates of `ℝ^d`. -/
def embT (D d : ℕ) : Fin d → Option (Fin D) :=
  fun i => if h : i.val < D then some ⟨i.val, h⟩ else none

/-- Copy `ℝ³` into the coordinates `D, D+1, D+2` of `ℝ^d`. -/
def sel3 (D d : ℕ) : Fin d → Option (Fin 3) :=
  fun i => if h : D ≤ i.val ∧ i.val < D + 3 then some ⟨i.val - D, by omega⟩ else none

lemma eventually_small (r : ℕ) : ∀ᶠ w in 𝓝 (0 : Fin r → ℝ), ∀ i, |w i| < 1 / 2 := by
  refine Filter.eventually_all.mpr fun i => ?_
  have hc : ContinuousAt (fun w : Fin r → ℝ => |w i|) 0 := (continuous_apply i).abs.continuousAt
  exact hc.eventually_lt continuousAt_const (by norm_num)

/-- Germ of `max_d` at a point whose top tie is exactly the first `D` coordinates. -/
lemma maxd_germ_T {D d : ℕ} [NeZero D] [NeZero d] (hDd : D ≤ d) {q : Fin d → ℝ}
    (hq0 : ∀ i : Fin d, i.val < D → q i = 0) (hq1 : ∀ i : Fin d, D ≤ i.val → q i ≤ -1 / 2) :
    ∀ᶠ w in 𝓝 (0 : Fin D → ℝ), maxd (q + selMat (embT D d) *ᵥ w) = maxd q + maxd w := by
  have hD := NeZero.pos D
  have hq : maxd q = 0 := by
    apply maxd_eq_of
    · intro i
      by_cases hi : i.val < D
      · rw [hq0 i hi]
      · linarith [hq1 i (not_lt.mp hi)]
    · exact ⟨⟨0, by omega⟩, hq0 _ hD⟩
  filter_upwards [eventually_small D] with w hw
  rw [hq, zero_add]
  have hmax : -1 / 2 < maxd w := by
    have h1 := le_maxd w ⟨0, hD⟩
    have h2 := (abs_lt.mp (hw ⟨0, hD⟩)).1
    linarith
  obtain ⟨i0, hi0⟩ := exists_eq_maxd w
  apply maxd_eq_of
  · intro i
    simp only [Pi.add_apply, selMat_mulVec, embT]
    by_cases hi : i.val < D
    · simp only [hi, dite_true, Option.elim_some, hq0 i hi, zero_add]
      exact le_maxd w _
    · simp only [hi, dite_false, Option.elim_none, add_zero]
      linarith [hq1 i (not_lt.mp hi)]
  · refine ⟨⟨i0.val, by omega⟩, ?_⟩
    have hq' : q ⟨i0.val, by omega⟩ = 0 := hq0 _ i0.isLt
    simp only [Pi.add_apply, selMat_mulVec, embT, i0.isLt, dite_true, Option.elim_some, hq',
      zero_add, Fin.eta]
    exact hi0

/-- **Main Lemma (antipodal strata).** -/
theorem main_lemma {D m : ℕ} [NeZero D] (hD : ¬ AbsRep (maxd (d := D)) m)
    {d : ℕ} [NeZero d] (hd : D + 3 ≤ d) : ¬ AbsRep (maxd (d := d)) (m + 1) := by
  intro hrep
  obtain ⟨s, c, g, h, hs, hh, hg, e⟩ := hrep.absRepH maxd_posHomog
  -- Step (i): every `g k` vanishes on the top-tie stratum of `T = {0, …, D-1}`.
  have step1 : ∀ q : Fin d → ℝ, (∀ i : Fin d, i.val < D → q i = 0) →
      (∀ i : Fin d, D ≤ i.val → q i ≤ -1 / 2) → ∀ k ∈ s, g k q = 0 := by
    intro q hq0 hq1
    by_contra hne
    push Not at hne
    obtain ⟨k, hk, hgk⟩ := hne
    have hF := absRepH_of_germ (R1h_le_R1 hh) (fun k => R1h_le_R1 (hg k)) e q
      (selMat (embT D d)) (maxd_posHomog (d := D)) (maxd_germ_T (by omega) hq0 hq1)
    have hlt : (s.filter (fun k => g k q = 0)).card < s.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨k, hk, hgk⟩)
    exact hD (hF.absRep.mono (by omega))
  -- Step (ii): on the antipodal stratum each `g k` equals its (linear) odd part.
  choose wv hwv using fun k => R1h_parity (hg k)
  let φ : (Fin d → ℝ) → ℝ := h + ∑ k ∈ s, c k • fun x => |wv k ⬝ᵥ x|
  have hφ : φ ∈ R1 d :=
    (R1 d).add_mem (R1h_le_R1 hh) ((R1 d).sum_mem fun k _ =>
      (R1 d).smul_mem _ (R1h_le_R1 (abs_linear_mem_R1h (wv k))))
  have φx : ∀ x, φ x = h x + ∑ k ∈ s, c k * |wv k ⬝ᵥ x| := by
    intro x; simp [φ, Finset.sum_apply]
  -- Step (iii): a chart of the antipodal stratum around a triple tie.
  let p : Fin d → ℝ := fun i => if i.val < D then 0 else if i.val < D + 3 then 1 else 1 / 2
  let P := selMat (sel3 D d)
  have hψ : (fun y => φ (p + P *ᵥ y) - 1) ∈ R1 3 :=
    (R1 3).sub_mem (R1_comp_affine hφ P p) (const_mem_R1 1)
  apply not_R1_near_zero_max3 hψ
  filter_upwards [eventually_small 3] with y hy
  have x_lo : ∀ i : Fin d, i.val < D → (p + P *ᵥ y) i = 0 := by
    intro i hi
    have : ¬ (D ≤ i.val ∧ i.val < D + 3) := by omega
    simp [p, P, selMat_mulVec, sel3, hi, this]
  have x_mid : ∀ i : Fin d, ∀ hi : D ≤ i.val ∧ i.val < D + 3,
      (p + P *ᵥ y) i = 1 + y ⟨i.val - D, by omega⟩ := by
    intro i hi
    have h1 : ¬ i.val < D := by omega
    simp [p, P, selMat_mulVec, sel3, hi, h1]
  have x_hi : ∀ i : Fin d, D + 3 ≤ i.val → (p + P *ᵥ y) i = 1 / 2 := by
    intro i hi
    have h1 : ¬ i.val < D := by omega
    have h2 : ¬ i.val < D + 3 := by omega
    have h3 : ¬ (D ≤ i.val ∧ i.val < D + 3) := by omega
    simp [p, P, selMat_mulVec, sel3, h1, h2]
  have ymax : -1 / 2 < maxd y := by
    have h1 := le_maxd y 0
    have h2 := (abs_lt.mp (hy 0)).1
    linarith
  -- `max_d` on the chart is `1 + max₃`.
  have hmx : maxd (p + P *ᵥ y) = 1 + maxd y := by
    obtain ⟨j0, hj0⟩ := exists_eq_maxd y
    apply maxd_eq_of
    · intro i
      by_cases h1 : i.val < D
      · rw [x_lo i h1]; linarith
      · by_cases h2 : i.val < D + 3
        · rw [x_mid i ⟨not_lt.mp h1, h2⟩]; linarith [le_maxd y ⟨i.val - D, by omega⟩]
        · rw [x_hi i (not_lt.mp h2)]; linarith
    · refine ⟨⟨D + j0.val, by omega⟩, ?_⟩
      rw [x_mid _ ⟨by simp, by simp⟩]
      have : (⟨D + j0.val - D, by omega⟩ : Fin 3) = j0 := Fin.ext (by simp)
      rw [this, hj0]
  -- The antipodal point lies on the top-tie stratum, so every `g k` is linear at the chart point.
  have hgx : ∀ k ∈ s, g k (p + P *ᵥ y) = wv k ⬝ᵥ (p + P *ᵥ y) := by
    intro k hk
    have hneg0 : ∀ i : Fin d, i.val < D → (-(p + P *ᵥ y)) i = 0 := by
      intro i hi; simp [x_lo i hi]
    have hneg1 : ∀ i : Fin d, D ≤ i.val → (-(p + P *ᵥ y)) i ≤ -1 / 2 := by
      intro i hi
      by_cases h2 : i.val < D + 3
      · have := (abs_lt.mp (hy ⟨i.val - D, by omega⟩)).1
        simp only [Pi.neg_apply]
        rw [x_mid i ⟨hi, h2⟩]
        linarith
      · simp only [Pi.neg_apply]
        rw [x_hi i (not_lt.mp h2)]
        norm_num
    have h1 := hwv k (p + P *ᵥ y)
    have h2 := step1 _ hneg0 hneg1 k hk
    linarith
  have hfin : maxd (p + P *ᵥ y) = φ (p + P *ᵥ y) := by
    rw [φx, e]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hgx k hk]
  show φ (p + P *ᵥ y) - 1 = maxd y
  linarith

end ReluMax

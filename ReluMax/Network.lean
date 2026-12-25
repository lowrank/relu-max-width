module

public import ReluMax.Bounds

@[expose] public section

/-!
# Networks with two hidden layers (Theorem C)

A network `N : Net n w1 w2` computes
`N.eval x = c0 + ∑_k c k * relu (b k + ∑_j B k j * relu (A j ⬝ᵥ x + a j))`.

* `Net.absRep_of_exact`: if `N` computes `max_d` exactly on `ℝ^d`, then `μ(max_d) ≤ w2 - 1`.
* `Net.width_ge`: then `w2 ≥ ⌊d/3⌋ + 1`, whatever `w1` is.
* `Net.width_ge_of_five`: assuming Theorem A (`μ(max₅) ≥ 2`), `w2 ≥ ⌊(d+4)/3⌋` for `d ≥ 3`.
-/

open Finset Filter Topology Matrix

namespace ReluMax

/-- A ReLU network on `ℝⁿ` with two hidden layers of widths `w1` and `w2`. -/
structure Net (n w1 w2 : ℕ) where
  /-- first-layer weights -/
  A : Matrix (Fin w1) (Fin n) ℝ
  /-- first-layer biases -/
  a : Fin w1 → ℝ
  /-- second-layer weights -/
  B : Matrix (Fin w2) (Fin w1) ℝ
  /-- second-layer biases -/
  b : Fin w2 → ℝ
  /-- output weights -/
  c : Fin w2 → ℝ
  /-- output bias -/
  c0 : ℝ

namespace Net

variable {n w1 w2 : ℕ} (N : Net n w1 w2)

/-- Pre-activation of the second-layer neuron `k`. -/
noncomputable def pre (k : Fin w2) (x : Fin n → ℝ) : ℝ :=
  N.b k + ∑ j, N.B k j * relu (N.A j ⬝ᵥ x + N.a j)

/-- The function computed by the network. -/
noncomputable def eval (x : Fin n → ℝ) : ℝ :=
  N.c0 + ∑ k, N.c k * relu (N.pre k x)

lemma pre_mem (k : Fin w2) : N.pre k ∈ R1 n := by
  have : N.pre k = (fun _ => N.b k) + ∑ j, N.B k j • fun x => relu (N.A j ⬝ᵥ x + N.a j) := by
    funext x; simp [pre, Finset.sum_apply]
  rw [this]
  exact (R1 n).add_mem (const_mem_R1 _)
    ((R1 n).sum_mem fun j _ => (R1 n).smul_mem _ (ridge_mem_R1 _ _))

/-- Extend a `Fin w2`-indexed family by zero to `ℕ`. -/
noncomputable def ext {β : Type*} [Zero β] (f : Fin w2 → β) (k : ℕ) : β :=
  if h : k < w2 then f ⟨k, h⟩ else 0

lemma sum_range_ext (F : Fin w2 → ℝ) (G : ℕ → ℝ) (hG : ∀ k : Fin w2, G k = F k) :
    ∑ k ∈ range w2, G k = ∑ k, F k := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => hG k

lemma w2_pos {d : ℕ} [NeZero d] (N : Net d w1 w2) (hN : ∀ x, N.eval x = maxd x) : 0 < w2 := by
  by_contra h0
  have hw : w2 = 0 := by omega
  subst hw
  have h1 := hN 0
  have h2 := hN (fun _ => 1)
  simp only [eval, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2
  rw [maxd_zero] at h1
  rw [maxd_const] at h2
  linarith

/-- **Theorem C, first half.** A network computing `max_d` exactly on `ℝ^d` gives a
representation with at most `w2 - 1` absolute values. -/
theorem absRep_of_exact {d : ℕ} [NeZero d] (N : Net d w1 w2) (hN : ∀ x, N.eval x = maxd x) :
    AbsRep (maxd (d := d)) (w2 - 1) := by
  by_cases hcase : ∃ k : Fin w2, N.pre k 0 ≠ 0
  · -- Case 1: some second-layer neuron is active or inactive at `0`.
    obtain ⟨k0, hk0⟩ := hcase
    let h0 : (Fin d → ℝ) → ℝ := (fun _ => N.c0) + ∑ k, (N.c k / 2) • N.pre k
    have hh0 : h0 ∈ R1 d := (R1 d).add_mem (const_mem_R1 _)
      ((R1 d).sum_mem fun k _ => (R1 d).smul_mem _ (N.pre_mem k))
    have hg : ∀ k, ext N.pre k ∈ R1 d := by
      intro k; unfold ext; split_ifs
      · exact N.pre_mem _
      · exact (R1 d).zero_mem
    have e : ∀ x, maxd x = h0 x + ∑ k ∈ range w2, ext (fun k => N.c k / 2) k * |ext N.pre k x| := by
      intro x
      rw [← hN x, sum_range_ext (fun k => N.c k / 2 * |N.pre k x|) _
        (fun k => by simp [ext, k.isLt])]
      simp only [eval, h0, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [relu_eq_half]; ring
    have := absRepH_of_germ hh0 hg e 0 (1 : Matrix (Fin d) (Fin d) ℝ) maxd_posHomog
      (Eventually.of_forall fun w => by simp [maxd_zero])
    refine this.absRep.mono ?_
    have hlt : ((range w2).filter (fun k => ext N.pre k 0 = 0)).card < (range w2).card := by
      apply Finset.card_lt_card
      refine Finset.filter_ssubset.mpr ⟨k0.val, Finset.mem_range.mpr k0.isLt, ?_⟩
      simpa [ext, k0.isLt] using hk0
    rw [Finset.card_range] at hlt
    omega
  · -- Case 2: every second-layer neuron vanishes at `0`; the network is homogeneous near `0`.
    push Not at hcase
    choose G hG eG using fun k : Fin w2 => R1_germ (N.pre_mem k) 0
    have hc0 : N.c0 = 0 := by
      have := hN 0
      simp only [eval, hcase, relu_zero, mul_zero, Finset.sum_const_zero, add_zero] at this
      rw [this, maxd_zero]
    let F : (Fin d → ℝ) → ℝ := fun z => ∑ k, N.c k * relu (G k z)
    have hF : PosHomog F := by
      intro t ht z
      simp only [F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [R1h_posHomog (hG k) t ht, relu_mul_of_nonneg ht]; ring
    have hglob : maxd = F := by
      apply PosHomog.eq_of_eventuallyEq maxd_posHomog hF
      have ev : ∀ᶠ z in 𝓝 (0 : Fin d → ℝ), ∀ k : Fin w2, N.pre k z = G k z := by
        refine Filter.eventually_all.mpr fun k => ?_
        filter_upwards [eG k] with z hz
        rw [zero_add, hcase k, zero_add] at hz
        exact hz
      filter_upwards [ev] with z hz
      rw [← hN z]
      simp only [eval, hc0, zero_add, F, hz]
    -- some `G k` is nonzero at the all-ones point
    obtain ⟨k0, hk0⟩ : ∃ k : Fin w2, G k (fun _ => 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := congrFun hglob (fun _ => 1)
      simp only [F, hall, relu_zero, mul_zero, Finset.sum_const_zero] at h1
      rw [maxd_const] at h1
      exact one_ne_zero h1
    let h1 : (Fin d → ℝ) → ℝ := ∑ k, (N.c k / 2) • G k
    have hh1 : h1 ∈ R1 d := R1h_le_R1 ((R1h d).sum_mem fun k _ => (R1h d).smul_mem _ (hG k))
    have hg : ∀ k, ext G k ∈ R1 d := by
      intro k; unfold ext; split_ifs
      · exact R1h_le_R1 (hG _)
      · exact (R1 d).zero_mem
    have e : ∀ x, maxd x = h1 x + ∑ k ∈ range w2, ext (fun k => N.c k / 2) k * |ext G k x| := by
      intro x
      rw [hglob, sum_range_ext (fun k => N.c k / 2 * |G k x|) _ (fun k => by simp [ext, k.isLt])]
      simp only [F, h1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [relu_eq_half]; ring
    have := absRepH_of_germ hh1 hg e (fun _ => 1) (1 : Matrix (Fin d) (Fin d) ℝ) maxd_posHomog
      (Eventually.of_forall fun w => by
        rw [Matrix.one_mulVec, add_comm, maxd_add_const, maxd_const, add_comm])
    refine this.absRep.mono ?_
    have hlt : ((range w2).filter (fun k => ext G k (fun _ => 1) = 0)).card < (range w2).card := by
      apply Finset.card_lt_card
      refine Finset.filter_ssubset.mpr ⟨k0.val, Finset.mem_range.mpr k0.isLt, ?_⟩
      simpa [ext, k0.isLt] using hk0
    rw [Finset.card_range] at hlt
    omega

/-- **Theorem C (elementary form).** A two-hidden-layer ReLU network that computes `max_d`
exactly on `ℝ^d` has second hidden width `w2 ≥ ⌊d/3⌋ + 1`, whatever its first width. -/
theorem width_ge {d : ℕ} [NeZero d] (N : Net d w1 w2) (hN : ∀ x, N.eval x = maxd x) :
    d / 3 + 1 ≤ w2 := by
  have hpos := N.w2_pos hN
  by_contra hlt
  exact mu_maxd_ge (d := d) (m := w2 - 1) (by omega) (N.absRep_of_exact hN)

/-- **Theorem C.** Assuming Theorem A (`μ(max₅) ≥ 2`), a two-hidden-layer ReLU network that
computes `max_d` exactly on `ℝ^d`, `d ≥ 3`, has second hidden width `w2 ≥ ⌊(d+4)/3⌋`. -/
theorem width_ge_of_five (hA : ¬ AbsRep (maxd (d := 5)) 1) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (N : Net d w1 w2) (hN : ∀ x, N.eval x = maxd x) : (d + 4) / 3 ≤ w2 := by
  have hpos := N.w2_pos hN
  by_contra hlt
  exact mu_maxd_ge_of_five hA hd (m := w2 - 1) (by omega) (N.absRep_of_exact hN)

end Net

end ReluMax

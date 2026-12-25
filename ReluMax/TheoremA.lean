module

public import ReluMax.Bounds
public import ReluMax.Network

@[expose] public section

/-!
# Theorem A: `μ(max₅) ≥ 2`, and the unconditional bounds

We prove a stronger statement, `not_two_branch_max5`: there are no `A, B ∈ R1h 5` with
`max₅ x ∈ {A x, B x}` for every `x`. A representation `max₅ = h + c |g|` (homogenized) gives
such a pair, `A = h + c g` and `B = h - c g`.

Proof of `not_two_branch_max5`.
1. (Parity) `A z - A (-z) = w_A ⬝ z` and `B z - B (-z) = w_B ⬝ z`.
2. (Free index) Some index `e` has `w_A, w_B ≠ e_t + e_e` for every `t`: each of `w_A`, `w_B`
   rules out at most two indices, and there are five.
3. (Pairing) Near a point `q` with `q_e = 0`, three coordinates equal to `1` and one equal to
   `1/2`, we have `max (-x) = -x_e`. If `max = A` at both `x` and `-x`, then
   `w_A ⬝ x = x_i + x_e` for an argmax `i`: a proper hyperplane, by the choice of `e`.
   Off these hyperplanes, `W x := max x + max (-x)` is `A x + B (-x)` or `B x + A (-x)`,
   two values that differ by the linear function `(w_A - w_B) ⬝ x`. By density and
   continuity this dichotomy holds on the whole neighbourhood.
4. (Connectedness) Two continuous branches with linear difference on a convex set combine
   into one: `W = A x + B (-x) + ρ x` near `q`, with `ρ ∈ R1h`.
5. (Slice) Along `q + (0, y₀, y₁, y₂, 0)` (in coordinates permuted so that `e` comes first),
   `W = 1 + max₃ y`. So `max₃` agrees near `0` with a one-hidden-layer function, which
   contradicts Lemma Y′ (`not_R1_near_zero_max3`).

With Theorem A in hand, Theorem B (`μ(max_d) ≥ ⌊(d+1)/3⌋`) and Theorem C
(`w₂ ≥ ⌊(d+4)/3⌋`) hold unconditionally: `mu_maxd_lower` and `Net.width_lower`.
-/

open Finset Filter Topology Matrix Set

namespace ReluMax

section density

variable {n : ℕ}

/-- The complement of a proper hyperplane is dense. -/
lemma dense_dotProduct_ne {u : Fin n → ℝ} (hu : u ≠ 0) :
    Dense {x : Fin n → ℝ | u ⬝ᵥ x ≠ 0} := by
  intro x
  by_cases hx : u ⬝ᵥ x = 0
  · have huu : u ⬝ᵥ u ≠ 0 := fun h => hu (dotProduct_self_eq_zero.mp h)
    have ht : Tendsto (fun t : ℝ => x + t • u) (𝓝[≠] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 (x + (0 : ℝ) • u)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht0
    show u ⬝ᵥ (x + t • u) ≠ 0
    rw [dotProduct_add, dotProduct_smul, hx, smul_eq_mul, zero_add]
    exact mul_ne_zero ht0 huu
  · exact subset_closure hx

/-- The complement of finitely many proper hyperplanes is dense. -/
lemma dense_forall_dotProduct_ne {ι : Type*} [Finite ι] {u : ι → Fin n → ℝ}
    (hu : ∀ i, u i ≠ 0) : Dense {x : Fin n → ℝ | ∀ i, u i ⬝ᵥ x ≠ 0} := by
  have e : {x : Fin n → ℝ | ∀ i, u i ⬝ᵥ x ≠ 0} = ⋂ i, {x | u i ⬝ᵥ x ≠ 0} := by
    ext x; simp
  rw [e]
  exact dense_iInter_of_isOpen
    (fun i => isOpen_ne_fun (continuous_const.dotProduct continuous_id) continuous_const)
    (fun i => dense_dotProduct_ne (hu i))

end density

section branches

variable {n : ℕ}

/-- On a preconnected set where `L ≠ 0`, a continuous `F` with `F ∈ {0, -L}` pointwise is
identically `0` or identically `-L`. -/
lemma branch_const {S : Set (Fin n → ℝ)} (hS : IsPreconnected S) {F L : (Fin n → ℝ) → ℝ}
    (hF : Continuous F) (hL : Continuous L) (hne : ∀ x ∈ S, L x ≠ 0)
    (h : ∀ x ∈ S, F x * (F x + L x) = 0) :
    (∀ x ∈ S, F x = 0) ∨ (∀ x ∈ S, F x = -L x) := by
  have hs : Continuous fun x => (2 * F x + L x) * L x :=
    ((continuous_const.mul hF).add hL).mul hL
  have key : ∀ x ∈ S, (F x = 0 ∧ 0 < (2 * F x + L x) * L x) ∨
      (F x = -L x ∧ (2 * F x + L x) * L x < 0) := by
    intro x hx
    have hL2 : 0 < L x * L x := mul_self_pos.mpr (hne x hx)
    rcases mul_eq_zero.mp (h x hx) with h0 | h0
    · left
      refine ⟨h0, ?_⟩
      have : (2 * F x + L x) * L x = L x * L x := by rw [h0]; ring
      rw [this]; exact hL2
    · right
      have hF' : F x = -L x := by linarith
      refine ⟨hF', ?_⟩
      have : (2 * F x + L x) * L x = -(L x * L x) := by rw [hF']; ring
      rw [this]; linarith
  rcases hS.subset_or_subset (isOpen_lt continuous_const hs) (isOpen_lt hs continuous_const)
      (Set.disjoint_left.mpr fun x h1 h2 => lt_asymm (show (0 : ℝ) < _ from h1) h2)
      (fun x hx => by
        rcases key x hx with ⟨-, h1⟩ | ⟨-, h1⟩
        · exact Or.inl h1
        · exact Or.inr h1) with hsub | hsub
  · left
    intro x hx
    rcases key x hx with ⟨h0, -⟩ | ⟨-, h1⟩
    · exact h0
    · exact (lt_asymm (hsub hx) h1).elim
  · right
    intro x hx
    rcases key x hx with ⟨-, h1⟩ | ⟨h0, -⟩
    · exact (lt_asymm h1 (hsub hx)).elim
    · exact h0

/-- **Two branches with linear difference.** If `F` is continuous and `F ∈ {0, -v ⬝ x}`
pointwise on a convex set `U`, then `F` agrees on `U` with a homogeneous one-hidden-layer
function (one of `0`, `relu (-v ⬝ x)`, `-relu (v ⬝ x)`, `-v ⬝ x`). -/
lemma two_branch {U : Set (Fin n → ℝ)} (hU : Convex ℝ U) {F : (Fin n → ℝ) → ℝ}
    (hF : Continuous F) (v : Fin n → ℝ) (h : ∀ x ∈ U, F x * (F x + v ⬝ᵥ x) = 0) :
    ∃ ρ ∈ R1h n, ∀ x ∈ U, F x = ρ x := by
  have hL : Continuous fun x : Fin n → ℝ => v ⬝ᵥ x := continuous_const.dotProduct continuous_id
  have hlin : IsLinearMap ℝ fun x : Fin n → ℝ => v ⬝ᵥ x :=
    ⟨dotProduct_add v, fun c x => dotProduct_smul c v x⟩
  have cpos : Convex ℝ (U ∩ {x | 0 < v ⬝ᵥ x}) := hU.inter (convex_halfSpace_gt hlin 0)
  have cneg : Convex ℝ (U ∩ {x | v ⬝ᵥ x < 0}) := hU.inter (convex_halfSpace_lt hlin 0)
  have hpos := branch_const cpos.isPreconnected hF hL (fun x hx => hx.2.ne')
    (fun x hx => h x hx.1)
  have hneg := branch_const cneg.isPreconnected hF hL (fun x hx => hx.2.ne)
    (fun x hx => h x hx.1)
  have hzero : ∀ x ∈ U, v ⬝ᵥ x = 0 → F x = 0 := by
    intro x hx h0
    have := h x hx
    rwa [h0, add_zero, mul_self_eq_zero] at this
  rcases hpos with hp | hp <;> rcases hneg with hn | hn
  · refine ⟨0, (R1h n).zero_mem, fun x hx => ?_⟩
    rcases lt_trichotomy (v ⬝ᵥ x) 0 with hlt | heq | hgt
    · exact hn x ⟨hx, hlt⟩
    · exact hzero x hx heq
    · exact hp x ⟨hx, hgt⟩
  · refine ⟨fun x => relu ((-v) ⬝ᵥ x), ridge_mem_R1h (-v), fun x hx => ?_⟩
    simp only [neg_dotProduct]
    rcases lt_trichotomy (v ⬝ᵥ x) 0 with hlt | heq | hgt
    · rw [hn x ⟨hx, hlt⟩, relu_of_pos (by linarith)]
    · rw [hzero x hx heq, heq, neg_zero, relu_zero]
    · rw [hp x ⟨hx, hgt⟩, relu_of_neg (by linarith)]
  · refine ⟨fun x => -relu (v ⬝ᵥ x), (R1h n).neg_mem (ridge_mem_R1h v), fun x hx => ?_⟩
    beta_reduce
    rcases lt_trichotomy (v ⬝ᵥ x) 0 with hlt | heq | hgt
    · rw [hn x ⟨hx, hlt⟩, relu_of_neg hlt, neg_zero]
    · rw [hzero x hx heq, heq, relu_zero, neg_zero]
    · rw [hp x ⟨hx, hgt⟩, relu_of_pos hgt]
  · refine ⟨fun x => -(v ⬝ᵥ x), (R1h n).neg_mem (linear_mem_R1h v), fun x hx => ?_⟩
    beta_reduce
    rcases lt_trichotomy (v ⬝ᵥ x) 0 with hlt | heq | hgt
    · exact hn x ⟨hx, hlt⟩
    · rw [hzero x hx heq, heq, neg_zero]
    · exact hp x ⟨hx, hgt⟩

end branches

section aux

lemma continuous_maxd {d : ℕ} [NeZero d] : Continuous (maxd (d := d)) := by
  have : Continuous fun x : Fin d → ℝ => (Finset.univ.sup' univ_nonempty_fin fun i => x i) :=
    Continuous.finset_sup'_apply univ_nonempty_fin fun i _ => continuous_apply i
  exact this

lemma maxd_comp_perm {d : ℕ} [NeZero d] (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    maxd (fun i => x (σ i)) = maxd x := by
  apply maxd_eq_of (fun i => le_maxd x (σ i))
  obtain ⟨i, hi⟩ := exists_eq_maxd x
  exact ⟨σ.symm i, by simp [hi]⟩

lemma R1h_comp_neg {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} (hΦ : Φ ∈ R1h n) :
    (fun x => Φ (-x)) ∈ R1h n := by
  have h := R1h_comp_linear hΦ (-1 : Matrix (Fin n) (Fin n) ℝ)
  simpa [neg_mulVec] using h

/-- At most two indices `e` admit a `t` with `w = e_t + e_e`. -/
lemma card_le_two_of_bad (w : Fin 5 → ℝ) (S : Finset (Fin 5))
    (hS : ∀ e ∈ S, ∃ t, w = Pi.single t 1 + Pi.single e 1) : S.card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  obtain ⟨t₀, h₀⟩ := hS e₀ he₀
  refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_le_two (a := t₀) (b := e₀))
  obtain ⟨t, ht⟩ := hS e he
  have h1 : w e ≠ 0 := by
    rw [ht, Pi.add_apply, Pi.single_eq_same, Pi.single_apply]
    split_ifs <;> norm_num
  rw [h₀, Pi.add_apply, Pi.single_apply, Pi.single_apply] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hne
  push Not at hne
  rw [ite_eq_right hne.1, ite_eq_right hne.2] at h1
  norm_num at h1

/-- **Free index.** Some `e` has `w_A, w_B ≠ e_t + e_e` for every `t`. -/
lemma exists_good_index (wA wB : Fin 5 → ℝ) : ∃ e : Fin 5, ∀ t : Fin 5,
    wA ≠ Pi.single t 1 + Pi.single e 1 ∧ wB ≠ Pi.single t 1 + Pi.single e 1 := by
  classical
  let SA := Finset.univ.filter fun e : Fin 5 => ∃ t, wA = Pi.single t 1 + Pi.single e 1
  let SB := Finset.univ.filter fun e : Fin 5 => ∃ t, wB = Pi.single t 1 + Pi.single e 1
  have hA : SA.card ≤ 2 := card_le_two_of_bad wA SA fun e he => (Finset.mem_filter.mp he).2
  have hB : SB.card ≤ 2 := card_le_two_of_bad wB SB fun e he => (Finset.mem_filter.mp he).2
  have hcard : (SA ∪ SB).card < (Finset.univ : Finset (Fin 5)).card := by
    have := Finset.card_union_le SA SB
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨e, fun t => ⟨fun h => he (Finset.mem_union_left _ ?_),
    fun h => he (Finset.mem_union_right _ ?_)⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, h⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, h⟩

/-- Base point `(0, 1, 1, 1, 1/2)`: unique minimum at `0`, a triple top tie, one middle value. -/
noncomputable def q5 : Fin 5 → ℝ := ![0, 1, 1, 1, 1 / 2]

/-- Copy `ℝ³` into the coordinates `1, 2, 3` of `ℝ⁵`. -/
def τ5 : Fin 5 → Option (Fin 3) := ![none, some 0, some 1, some 2, none]

lemma q5_ge {k : Fin 5} (hk : k ≠ 0) : 1 / 2 ≤ q5 k := by
  fin_cases k <;> simp [q5] at hk ⊢ <;> norm_num

lemma slice5_apply (y : Fin 3 → ℝ) (k : Fin 5) :
    (q5 + selMat τ5 *ᵥ y) k = q5 k + (τ5 k).elim 0 y := by
  rw [Pi.add_apply, selMat_mulVec]

lemma maxd_slice5 {y : Fin 3 → ℝ} (hy : ∀ j, |y j| < 1 / 4) :
    maxd (q5 + selMat τ5 *ᵥ y) = 1 + maxd y := by
  have a0 := le_maxd y 0
  have a1 := le_maxd y 1
  have a2 := le_maxd y 2
  have b0 := (abs_lt.mp (hy 0)).1
  apply le_antisymm
  · rw [maxd_le_iff]
    intro k
    rw [slice5_apply]
    fin_cases k <;> simp [q5, τ5] <;> linarith
  · have h1 := le_maxd (q5 + selMat τ5 *ᵥ y) 1
    have h2 := le_maxd (q5 + selMat τ5 *ᵥ y) 2
    have h3 := le_maxd (q5 + selMat τ5 *ᵥ y) 3
    rw [slice5_apply] at h1 h2 h3
    generalize maxd (q5 + selMat τ5 *ᵥ y) = M at h1 h2 h3 ⊢
    simp [q5, τ5] at h1 h2 h3
    have : maxd y ≤ M - 1 := by
      rw [maxd_le_iff]
      intro j
      fin_cases j <;> simp <;> linarith
    linarith

lemma maxd_neg_slice5 {y : Fin 3 → ℝ} (hy : ∀ j, |y j| < 1 / 4) :
    maxd (-(q5 + selMat τ5 *ᵥ y)) = 0 := by
  have b0 := (abs_lt.mp (hy 0)).1
  have b1 := (abs_lt.mp (hy 1)).1
  have b2 := (abs_lt.mp (hy 2)).1
  apply maxd_eq_of
  · intro k
    rw [Pi.neg_apply, slice5_apply]
    fin_cases k <;> simp [q5, τ5] <;> linarith
  · exact ⟨0, by rw [Pi.neg_apply, slice5_apply]; simp [q5, τ5]⟩

end aux

/-- **Theorem A, strong form.** `max₅` is not pointwise selected from two homogeneous
one-hidden-layer functions. -/
theorem not_two_branch_max5 {A B : (Fin 5 → ℝ) → ℝ} (hA : A ∈ R1h 5) (hB : B ∈ R1h 5)
    (hmax : ∀ x, maxd x = A x ∨ maxd x = B x) : False := by
  obtain ⟨wA, hwA⟩ := R1h_parity hA
  obtain ⟨wB, hwB⟩ := R1h_parity hB
  obtain ⟨e, he⟩ := exists_good_index wA wB
  -- coordinates in which `e` comes first
  obtain ⟨σ, hσ0⟩ : ∃ σ : Equiv.Perm (Fin 5), σ 0 = e :=
    ⟨Equiv.swap 0 e, Equiv.swap_apply_left 0 e⟩
  have hσe : ∀ i, σ.symm i = 0 ↔ i = e := fun i => by rw [Equiv.symm_apply_eq, hσ0]
  -- the base point and its neighbourhood `ball q (1/4)`
  obtain ⟨q, hq⟩ : ∃ q : Fin 5 → ℝ, q = fun i => q5 (σ.symm i) := ⟨_, rfl⟩
  have hqe : q e = 0 := by simp [hq, (hσe e).mpr rfl, q5]
  have hqi : ∀ i, i ≠ e → 1 / 2 ≤ q i := fun i hi => by
    rw [hq]; exact q5_ge fun h => hi ((hσe i).mp h)
  have hcoord : ∀ x ∈ Metric.ball q (1 / 4), ∀ i, |x i - q i| < 1 / 4 := by
    intro x hx i
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have := hx i
    rwa [Real.dist_eq] at this
  have hmin : ∀ x ∈ Metric.ball q (1 / 4), maxd (-x) = -x e := by
    intro x hx
    apply maxd_eq_of
    · intro i
      rw [Pi.neg_apply, neg_le_neg_iff]
      by_cases hi : i = e
      · rw [hi]
      · have h1 := abs_lt.mp (hcoord x hx i)
        have h2 := abs_lt.mp (hcoord x hx e)
        have h3 := hqi i hi
        linarith
    · exact ⟨e, rfl⟩
  -- the excluded hyperplanes
  obtain ⟨u, hu⟩ : ∃ u : Bool × Fin 5 → Fin 5 → ℝ,
      u = fun p => (if p.1 then wA else wB) - Pi.single p.2 1 - Pi.single e 1 := ⟨_, rfl⟩
  have hu0 : ∀ p, u p ≠ 0 := by
    rintro ⟨b, t⟩ h0
    rw [hu] at h0
    simp only at h0
    rw [sub_sub, sub_eq_zero] at h0
    cases b
    · exact (he t).2 (by simpa using h0)
    · exact (he t).1 (by simpa using h0)
  have hGd : Dense {x : Fin 5 → ℝ | ∀ p, u p ⬝ᵥ x ≠ 0} := dense_forall_dotProduct_ne hu0
  -- the pairing relation
  obtain ⟨F, hF⟩ : ∃ F : (Fin 5 → ℝ) → ℝ, F = fun x => maxd x + maxd (-x) - (A x + B (-x)) :=
    ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    exact (continuous_maxd.add (continuous_maxd.comp continuous_neg)).sub
      ((R1h_continuous hA).add ((R1h_continuous hB).comp continuous_neg))
  have hrelG : ∀ x ∈ Metric.ball q (1 / 4) ∩ {x : Fin 5 → ℝ | ∀ p, u p ⬝ᵥ x ≠ 0},
      F x * (F x + (wA - wB) ⬝ᵥ x) = 0 := by
    rintro x ⟨hxN, hxG⟩
    rw [Set.mem_ofPred_eq] at hxG
    have hm := hmin x hxN
    obtain ⟨i, hi⟩ := exists_eq_maxd x
    have key : ∀ b : Bool, ∀ C : (Fin 5 → ℝ) → ℝ,
        (∀ z, C z - C (-z) = (if b then wA else wB) ⬝ᵥ z) →
        ¬ (maxd x = C x ∧ maxd (-x) = C (-x)) := by
      rintro b C hC ⟨h1, h2⟩
      apply hxG (b, i)
      have := hC x
      rw [hu]
      simp only [sub_dotProduct, single_dotProduct, one_mul]
      linarith
    have exA := key true A (by simpa using hwA)
    have exB := key false B (by simpa using hwB)
    have eA := hwA x
    have eB := hwB x
    rw [hF]
    simp only [sub_dotProduct]
    rcases hmax x with h1 | h1 <;> rcases hmax (-x) with h2 | h2
    · exact absurd ⟨h1, h2⟩ exA
    · rw [h1, h2]; ring
    · have : maxd x + maxd (-x) - (A x + B (-x)) + (wA ⬝ᵥ x - wB ⬝ᵥ x) = 0 := by
        rw [h1, h2]; linarith
      rw [this, mul_zero]
    · exact absurd ⟨h1, h2⟩ exB
  have hrel : ∀ x ∈ Metric.ball q (1 / 4), F x * (F x + (wA - wB) ⬝ᵥ x) = 0 := by
    have hcl : IsClosed {x : Fin 5 → ℝ | F x * (F x + (wA - wB) ⬝ᵥ x) = 0} :=
      isClosed_eq (hFc.mul (hFc.add (continuous_const.dotProduct continuous_id)))
        continuous_const
    intro x hx
    exact closure_minimal hrelG hcl (hGd.open_subset_closure_inter Metric.isOpen_ball hx)
  -- connectedness: one branch near `q`
  obtain ⟨ρ, hρ, hFρ⟩ := two_branch (convex_ball q (1 / 4)) hFc (wA - wB) hrel
  -- the slice `y ↦ q + M y`
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 5) (Fin 3) ℝ, M = selMat fun i => τ5 (σ.symm i) :=
    ⟨_, rfl⟩
  have hslice : ∀ y : Fin 3 → ℝ, q + M *ᵥ y = fun i => (q5 + selMat τ5 *ᵥ y) (σ.symm i) := by
    intro y; funext i
    simp only [hq, hM, Pi.add_apply, selMat_mulVec]
  have hφ : (fun y => A (q + M *ᵥ y) + B (-(q + M *ᵥ y)) + ρ (q + M *ᵥ y) - 1) ∈ R1 3 := by
    have hP : (fun x => A x + B (-x) + ρ x - 1) ∈ R1 5 :=
      (R1 5).sub_mem ((R1 5).add_mem ((R1 5).add_mem (R1h_le_R1 hA)
        (R1h_le_R1 (R1h_comp_neg hB))) (R1h_le_R1 hρ)) (const_mem_R1 1)
    exact R1_comp_affine hP M q
  apply not_R1_near_zero_max3 hφ
  have hsmall : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), ∀ j, |y j| < 1 / 4 := by
    refine Filter.eventually_all.mpr fun j => ?_
    have hc : ContinuousAt (fun w : Fin 3 → ℝ => |w j|) 0 :=
      (continuous_apply j).abs.continuousAt
    exact hc.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [hsmall] with y hy
  have hyN : q + M *ᵥ y ∈ Metric.ball q (1 / 4) := by
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)]
    intro i
    rw [Real.dist_eq, Pi.add_apply, add_sub_cancel_left]
    simp only [hM, selMat_mulVec]
    cases h : τ5 (σ.symm i) with
    | none => norm_num
    | some j => simpa using hy j
  have h1 := hFρ _ hyN
  have hmax' : maxd (q + M *ᵥ y) = 1 + maxd y := by
    have := maxd_comp_perm σ.symm (q5 + selMat τ5 *ᵥ y)
    rw [maxd_slice5 hy] at this
    rw [hslice]; exact this
  have hmin' : maxd (-(q + M *ᵥ y)) = 0 := by
    have := maxd_comp_perm σ.symm (-(q5 + selMat τ5 *ᵥ y))
    rw [maxd_neg_slice5 hy] at this
    rw [hslice]; exact this
  rw [hF] at h1
  simp only at h1
  rw [hmax', hmin'] at h1
  show A (q + M *ᵥ y) + B (-(q + M *ᵥ y)) + ρ (q + M *ᵥ y) - 1 = maxd y
  linarith

/-- **Theorem A.** `μ(max₅) ≥ 2`: `max₅` is not `h + c |g|` with `h, g` one-hidden-layer. -/
theorem mu_max5 : ¬ AbsRep (maxd (d := 5)) 1 := by
  intro h
  obtain ⟨s, c, g, φ, hs, hφ, hg, e⟩ := h.absRepH maxd_posHomog
  rcases Nat.lt_or_ge s.card 1 with h0 | h1
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hs0
    exact not_two_branch_max5 hφ hφ fun x => Or.inl (by simpa using e x)
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    refine not_two_branch_max5 ((R1h 5).add_mem hφ ((R1h 5).smul_mem (c k) (hg k)))
      ((R1h 5).sub_mem hφ ((R1h 5).smul_mem (c k) (hg k))) fun x => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [e x, Finset.sum_singleton]
    rcases le_or_gt 0 (g k x) with hpos | hneg
    · left; rw [abs_of_nonneg hpos]
    · right; rw [abs_of_neg hneg]; ring

/-- **Theorem B.** `μ(max_d) ≥ ⌊(d+1)/3⌋` for every `d ≥ 3`. -/
theorem mu_maxd_lower {d : ℕ} [NeZero d] (hd : 3 ≤ d) {m : ℕ} (hm : 3 * m + 2 ≤ d) :
    ¬ AbsRep (maxd (d := d)) m :=
  mu_maxd_ge_of_five mu_max5 hd hm

/-- **Theorem C.** A two-hidden-layer ReLU network that computes `max_d` exactly on `ℝ^d`,
`d ≥ 3`, has second hidden width `w2 ≥ ⌊(d+4)/3⌋`, whatever its first width. -/
theorem Net.width_lower {d w1 w2 : ℕ} [NeZero d] (hd : 3 ≤ d) (N : Net d w1 w2)
    (hN : ∀ x, N.eval x = maxd x) : (d + 4) / 3 ≤ w2 :=
  Net.width_ge_of_five mu_max5 hd N hN

end ReluMax

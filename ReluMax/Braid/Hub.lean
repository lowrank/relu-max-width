module

public import ReluMax.Braid.Closed
public import ReluMax.Braid.Psi

@[expose] public section

/-!
# Reflected neurons rarely survive (paper, Section 6.8)

For a reflected `h` on an `m`-set `E`, `m ≥ 6`, `surv h E ≤ 16720 / (m (m - 1))`
(`surv_reflected_le`). The proof is the hub argument of the paper: with the closed form
`surv h E = avg_U keep h U E [¬ cheap_U]` and `keep h U E = φ(Γ[E \ U]) ≤ 3/(3 + e(E \ U))`,
each term is bounded by a weighted sum of indicators `[a, b ∈ U]` of pairs, according to how `U`
meets the set `H` of high-degree vertices; a fixed pair lies in `U` for at most `C(m-2, 3)` of the
`C(m, 5)` sets `U`, and `20 C(m, 5) = m (m - 1) C(m-2, 3)`. The total weight is at most
`190 + 6 + 20 (20 + 12) = 836`, and `20 · 836 = 16720`.
-/

open Finset

namespace ReluMax.Braid

open scoped Classical

variable {d : ℕ}

/-! ### Cheap restrictions (paper, Lemma 6.16(d)) -/

lemma Quad.w_self (g : Quad d) (a : Fin d) : g.w a a = 0 := by simp [Quad.w]

lemma q_eq_w (g : Quad d) {a b : Fin d} (h : a < b) : g.q a b = g.w a b := by
  simp [Quad.w, h]

lemma eval_of_no_edges (g : Quad d) {S : Finset (Fin d)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a < b → g.q a b = 0) : g.eval S = ∑ a ∈ S, g.α a := by
  unfold Quad.eval
  rw [Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
    hS a ha b (mem_filter.mp hb).1 (mem_filter.mp hb).2, add_zero]

lemma linear_of_no_edges (g : Quad d) {U : Finset (Fin d)} (h0 : g.eval U = 0)
    (hU : ∀ a ∈ U, ∀ b ∈ U, a < b → g.q a b = 0) : g.IsLinearOn U :=
  ⟨g.α, by rw [← eval_of_no_edges g hU]; exact h0,
    fun S hS => eval_of_no_edges g fun a ha b hb => hU a (hS ha) b (hS hb)⟩

lemma eval_star_form (g : Quad d) {U S : Finset (Fin d)} {b0 : Fin d} (hSU : S ⊆ U)
    (hb0 : b0 ∈ S) (hedge : ∀ a ∈ U, ∀ b ∈ U, a ≠ b0 → b ≠ b0 → g.w a b = 0) :
    g.eval S = g.α b0 + ∑ x ∈ S.erase b0, (g.α x + g.w b0 x) := by
  have hS' : g.eval (S.erase b0) = ∑ x ∈ S.erase b0, g.α x :=
    eval_of_no_edges g fun a ha b hb hab => by
      rw [q_eq_w g hab]
      exact hedge a (hSU (mem_of_mem_erase ha)) b (hSU (mem_of_mem_erase hb))
        (ne_of_mem_erase ha) (ne_of_mem_erase hb)
  have := g.eval_insert (notMem_erase b0 S)
  rw [insert_erase hb0, hS'] at this
  rw [this, Finset.sum_add_distrib]
  ring

lemma star_of (g : Quad d) {U : Finset (Fin d)} {b0 : Fin d} (hb0 : b0 ∈ U) (h0 : g.eval U = 0)
    (hedge : ∀ a ∈ U, ∀ b ∈ U, a ≠ b0 → b ≠ b0 → g.w a b = 0)
    (hx : ∀ x ∈ U, x ≠ b0 → g.eval (U.erase x) = 0) : g.IsStarOn U := by
  have hpair : ∀ x ∈ U.erase b0, g.α x + g.w b0 x = 0 := by
    intro x hx'
    have hxU := mem_of_mem_erase hx'
    have hxb := ne_of_mem_erase hx'
    have h1 := g.eval_erase hxU
    rw [hx x hxU hxb, h0] at h1
    have h2 : ∑ b ∈ U.erase x, g.w x b = g.w x b0 := by
      rw [Finset.sum_eq_single b0]
      · intro b hb hbb0; exact hedge x hxU b (mem_of_mem_erase hb) hxb hbb0
      · intro h; exact absurd (mem_erase.mpr ⟨hxb.symm, hb0⟩) h
    rw [h2, g.w_symm x b0] at h1
    linarith
  have hα : g.α b0 = 0 := by
    have := eval_star_form g subset_rfl hb0 hedge
    rw [h0, Finset.sum_eq_zero hpair, add_zero] at this
    exact this.symm
  refine ⟨b0, hb0, g.α, fun S hS => ?_⟩
  split_ifs with hbS
  · rw [eval_star_form g hS hbS hedge, hα, zero_add]
    exact Finset.sum_eq_zero fun x hx =>
      hpair x (mem_erase.mpr ⟨ne_of_mem_erase hx, hS (mem_of_mem_erase hx)⟩)
  · exact eval_of_no_edges g fun a ha b hb hab => by
      rw [q_eq_w g hab]
      exact hedge a (hS ha) b (hS hb) (fun h => hbS (h ▸ ha)) (fun h => hbS (h ▸ hb))

lemma eval_eq_zero_of_keep_ne (g : Quad d) (U : Finset (Fin d)) : ∀ (n : ℕ) (E : Finset (Fin d)),
    (E \ U).card = n → U ⊆ E → keep g U E ≠ 0 → g.eval U = 0 := by
  intro n
  induction n with
  | zero =>
    intro E hn hUE hk
    have hEU : E = U := le_antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)) hUE
    subst hEU
    by_contra h0; exact hk (keep_of_ne h0)
  | succ n ih =>
    intro E hn hUE hk
    have h0 : g.eval E = 0 := by by_contra h0; exact hk (keep_of_ne h0)
    rw [keep_step h0 (by omega)] at hk
    obtain ⟨z, hz, hkz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hk)
    obtain ⟨hzE, hzU⟩ := mem_sdiff.mp hz
    exact ih (E.erase z) (by rw [erase_sdiff_comm, card_erase_of_mem hz, hn]; rfl)
      (subset_erase.mpr ⟨hUE, hzU⟩) hkz

/-! ### Edge counts -/

section Edges

variable (w : Fin d → Fin d → ℝ) (hw : ∀ a b, w a b = w b a)
include hw

lemma edgeCount_le_sdiff {V : Finset (Fin d)} :
    ∀ U ⊆ V, edgeCount w V ≤ edgeCount w (V \ U) + ∑ x ∈ U, deg w V x := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | insert a U ha ih =>
    intro hU
    have haV := hU (mem_insert_self a U)
    have h1 := ih ((subset_insert a U).trans hU)
    have hset : V \ insert a U = (V \ U).erase a := by
      ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have h2 := edgeCount_erase w hw (show a ∈ V \ U from mem_sdiff.mpr ⟨haV, ha⟩)
    have h3 : deg w (V \ U) a ≤ deg w V a := card_le_card fun u hu => by
      rw [mem_nbr] at hu ⊢; exact ⟨(mem_sdiff.mp hu.1).1, hu.2⟩
    rw [hset, sum_insert ha]
    omega

omit hw in
lemma card_hub_le (hw : ∀ a b, w a b = w b a) (V : Finset (Fin d)) :
    (V.filter fun v => 0 < edgeCount w V ∧ edgeCount w V ≤ 10 * deg w V v).card ≤ 20 := by
  set e := edgeCount w V
  set H := V.filter fun v => 0 < e ∧ e ≤ 10 * deg w V v
  rcases Nat.eq_zero_or_pos e with he | he
  · have : H = ∅ := filter_false_of_mem fun v _ h => by omega
    rw [this, card_empty]; omega
  have h1 : H.card * e ≤ ∑ v ∈ H, 10 * deg w V v := by
    have := Finset.card_nsmul_le_sum H (fun v => 10 * deg w V v) e
      (fun v hv => (mem_filter.mp hv).2.2)
    simpa using this
  have h2 : ∑ v ∈ H, 10 * deg w V v ≤ ∑ v ∈ V, 10 * deg w V v :=
    Finset.sum_le_sum_of_subset (filter_subset _ _)
  have h3 : ∑ v ∈ V, 10 * deg w V v = 10 * (2 * e) := by
    rw [← Finset.mul_sum, two_mul_edgeCount w hw V]
  have : H.card * e ≤ 20 * e := by omega
  exact Nat.le_of_mul_le_mul_right this he

lemma card_nonisolated_le (V : Finset (Fin d)) :
    (V.filter fun v => 0 < deg w V v).card ≤ 2 * edgeCount w V := by
  rw [two_mul_edgeCount w hw V]
  calc (V.filter fun v => 0 < deg w V v).card = ∑ _v ∈ V.filter fun v => 0 < deg w V v, 1 := by
        simp
    _ ≤ ∑ v ∈ V.filter fun v => 0 < deg w V v, deg w V v :=
        Finset.sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ ∑ v ∈ V, deg w V v := Finset.sum_le_sum_of_subset (filter_subset _ _)

end Edges

/-- The edges `(a, b)`, `a < b`, of the graph induced on `V`. -/
noncomputable def edgeSet (w : Fin d → Fin d → ℝ) (V : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  (V ×ˢ V).filter fun p => p.1 < p.2 ∧ w p.1 p.2 ≠ 0

lemma card_edgeSet (w : Fin d → Fin d → ℝ) (V : Finset (Fin d)) :
    (edgeSet w V).card = edgeCount w V := by
  unfold edgeSet edgeCount; congr

lemma mem_edgeSet {w : Fin d → Fin d → ℝ} {V : Finset (Fin d)} {p : Fin d × Fin d} :
    p ∈ edgeSet w V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ w p.1 p.2 ≠ 0 := by
  simp [edgeSet, and_assoc]

/-- The complete graph. -/
def wOne (a b : Fin d) : ℝ := if a = b then 0 else 1

lemma card_edgeSet_wOne {H : Finset (Fin d)} (hH : H.card ≤ 20) :
    (edgeSet wOne H).card ≤ 190 := by
  have hw : ∀ a b : Fin d, wOne a b = wOne b a := fun a b => by
    unfold wOne; by_cases h : a = b <;> simp [h, Ne.symm]
  have hdeg : ∀ x ∈ H, deg wOne H x = H.card - 1 := by
    intro x hx
    unfold deg
    rw [← card_erase_of_mem hx]
    congr 1
    ext u
    rw [mem_nbr]
    simp only [mem_erase, wOne]
    constructor
    · rintro ⟨hu, hux, -⟩; exact ⟨hux, hu⟩
    · rintro ⟨hux, hu⟩; exact ⟨hu, hux, by simp [hux]⟩
  have h2 := two_mul_edgeCount wOne hw H
  rw [Finset.sum_congr rfl hdeg, sum_const, smul_eq_mul] at h2
  rw [card_edgeSet]
  have : H.card * (H.card - 1) ≤ 20 * 19 :=
    Nat.mul_le_mul hH (by omega)
  omega

/-! ### Counting the sets `U` that contain a pair -/

/-- `[a ∈ U ∧ b ∈ U]`. -/
noncomputable def pairInd (a b : Fin d) (U : Finset (Fin d)) : ℝ :=
  if a ∈ U ∧ b ∈ U then 1 else 0

lemma pairInd_nonneg (a b : Fin d) (U : Finset (Fin d)) : 0 ≤ pairInd a b U := by
  unfold pairInd; split_ifs <;> norm_num

lemma pairInd_of_mem {a b : Fin d} {U : Finset (Fin d)} (ha : a ∈ U) (hb : b ∈ U) :
    pairInd a b U = 1 := by
  simp [pairInd, ha, hb]

lemma sum_pairInd_le (E : Finset (Fin d)) {a b : Fin d} (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) :
    ∑ U ∈ E.powersetCard 5, pairInd a b U ≤ ((E.card - 2).choose 3 : ℕ) := by
  unfold pairInd
  rw [Finset.sum_boole]
  have hb' : b ∈ E.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hcard : (((E.powersetCard 5).filter fun U => a ∈ U ∧ b ∈ U)).card ≤
      (((E.erase a).erase b).powersetCard 3).card := by
    refine card_le_card_of_injOn (fun U => (U.erase a).erase b) (fun U hU => ?_) ?_
    · obtain ⟨hU, haU, hbU⟩ := mem_filter.mp hU
      obtain ⟨hUE, hU5⟩ := mem_powersetCard.mp hU
      have hbU' : b ∈ U.erase a := mem_erase.mpr ⟨hab.symm, hbU⟩
      refine mem_powersetCard.mpr ⟨erase_subset_erase b (erase_subset_erase a hUE), ?_⟩
      rw [card_erase_of_mem hbU', card_erase_of_mem haU, hU5]
    · intro U hU V hV heq
      obtain ⟨-, haU, hbU⟩ := mem_filter.mp (mem_coe.mp hU)
      obtain ⟨-, haV, hbV⟩ := mem_filter.mp (mem_coe.mp hV)
      have hU' : U = insert a (insert b ((U.erase a).erase b)) := by
        rw [insert_erase (mem_erase.mpr ⟨hab.symm, hbU⟩), insert_erase haU]
      have hV' : V = insert a (insert b ((V.erase a).erase b)) := by
        rw [insert_erase (mem_erase.mpr ⟨hab.symm, hbV⟩), insert_erase haV]
      simp only at heq
      rw [hU', hV', heq]
  rw [card_powersetCard, card_erase_of_mem hb', card_erase_of_mem ha] at hcard
  have : E.card - 1 - 1 = E.card - 2 := by omega
  rw [this] at hcard
  exact_mod_cast hcard

lemma sum_weighted_le {ι : Type*} (E : Finset (Fin d)) (J : Finset ι) (a b : ι → Fin d)
    (κ : ι → ℝ) (hκ : ∀ j ∈ J, 0 ≤ κ j) (hJ : ∀ j ∈ J, a j ∈ E ∧ b j ∈ E ∧ a j ≠ b j) :
    ∑ U ∈ E.powersetCard 5, ∑ j ∈ J, κ j * pairInd (a j) (b j) U ≤
      ((E.card - 2).choose 3 : ℕ) * ∑ j ∈ J, κ j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.mul_sum, mul_comm ((E.card - 2).choose 3 : ℝ)]
  obtain ⟨ha, hb, hab⟩ := hJ j hj
  exact mul_le_mul_of_nonneg_left (sum_pairInd_le E ha hb hab) (hκ j hj)

lemma choose_identity (m : ℕ) (hm : 2 ≤ m) :
    m * (m - 1) * (m - 2).choose 3 = 20 * m.choose 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq k 3
  have h2 := Nat.add_one_mul_choose_eq (k + 1) 4
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  calc (k + 2) * (k + 1) * k.choose 3 = (k + 2) * ((k + 1) * k.choose 3) := by ring
    _ = (k + 2) * ((k + 1).choose 4 * 4) := by rw [h1]
    _ = ((k + 1 + 1) * (k + 1).choose 4) * 4 := by ring
    _ = 20 * (k + 2).choose 5 := by rw [h2]; ring

/-! ### The hub argument -/

lemma three_div_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : 3 / (3 + y) ≤ 3 / (3 + x) :=
  div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- **Reflected neurons rarely survive** (paper, Section 6.8). -/
theorem surv_reflected_le {h : Quad d} {E : Finset (Fin d)} {y : Fin d} {c : ℝ}
    (hr : Reflected h E y c) (hm : 6 ≤ E.card) :
    surv h E ≤ 16720 / ((E.card : ℝ) * ((E.card : ℝ) - 1)) := by
  set w := h.w
  have hw : ∀ a b, w a b = w b a := h.w_symm
  set e := edgeCount w E
  set H := E.filter fun v => 0 < e ∧ e ≤ 10 * deg w E v
  have hHE : H ⊆ E := filter_subset _ _
  have hH20 : H.card ≤ 20 := card_hub_le w hw E
  -- the data attached to a hub `h0`
  set e' : Fin d → ℕ := fun h0 => edgeCount w (E.erase h0)
  set M' : Fin d → Finset (Fin d) := fun h0 =>
    (E.erase h0).filter fun v => 0 < deg w (E.erase h0) v
  set H' : Fin d → Finset (Fin d) := fun h0 =>
    (E.erase h0).filter fun v => 0 < e' h0 ∧ e' h0 ≤ 10 * deg w (E.erase h0) v
  set X : Fin d → Finset (Fin d) := fun h0 =>
    (E.erase h0).filter fun x => x ∈ M' h0 ∨ x = y
  set κ2 : ℝ := 3 / (3 + (e : ℝ) / 2)
  set κ3 : Fin d → ℝ := fun h0 => 3 / (3 + ((M' h0).card : ℝ) / 4)
  have hκ2 : 0 ≤ κ2 := by positivity
  have hκ3 : ∀ h0, 0 ≤ κ3 h0 := fun h0 => by positivity
  set R : Finset (Fin d) → ℝ := fun U =>
    ∑ p ∈ edgeSet wOne H, 1 * pairInd p.1 p.2 U + ∑ p ∈ edgeSet w E, κ2 * pairInd p.1 p.2 U +
      ∑ h0 ∈ H, (∑ v ∈ H' h0, 1 * pairInd h0 v U + ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U)
  have hC0 : ∀ U h0, 0 ≤ ∑ v ∈ H' h0, 1 * pairInd h0 v U + ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U :=
    fun U h0 => add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (pairInd_nonneg _ _ _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (hκ3 h0) (pairInd_nonneg _ _ _))
  have hA0 : ∀ U, 0 ≤ ∑ p ∈ edgeSet wOne H, 1 * pairInd p.1 p.2 U := fun U =>
    Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (pairInd_nonneg _ _ _)
  have hB0 : ∀ U, 0 ≤ ∑ p ∈ edgeSet w E, κ2 * pairInd p.1 p.2 U := fun U =>
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ2 (pairInd_nonneg _ _ _)
  have hR0 : ∀ U, 0 ≤ R U := fun U =>
    add_nonneg (add_nonneg (hA0 U) (hB0 U)) (Finset.sum_nonneg fun h0 _ => hC0 U h0)
  -- `φ ≤ 3/(3 + e(E \ U))`
  have hphi : ∀ U ⊆ E, keep h U E ≤ 3 / (3 + (edgeCount w (E \ U) : ℝ)) := by
    intro U hU
    rw [keep_eq_phi hr hU]
    exact phi_le_edgeCount w hw _ y (fun v hv => by simp [hv]) _
  have hle1 : ∀ U ⊆ E, keep h U E ≤ 1 := fun U hU =>
    (hphi U hU).trans (by
      rw [div_le_one (by positivity)]
      linarith [(edgeCount w (E \ U)).cast_nonneg (α := ℝ)])
  -- the bound for one `U`
  have hU : ∀ U ∈ E.powersetCard 5, keep h U E * (if h.CheapOn U then 0 else 1) ≤ R U := by
    intro U hU
    obtain ⟨hUE, hU5⟩ := mem_powersetCard.mp hU
    by_cases hch : h.CheapOn U
    · simp only [hch, ite_true, mul_zero]; exact hR0 U
    simp only [hch, ite_false, mul_one]
    by_cases h2 : ∃ a ∈ U, ∃ b ∈ U, a < b ∧ a ∈ H ∧ b ∈ H
    · -- two hubs in `U`
      obtain ⟨a, ha, b, hb, hab, haH, hbH⟩ := h2
      have hmem : (a, b) ∈ edgeSet wOne H := mem_edgeSet.mpr ⟨haH, hbH, hab, by
        simp [wOne, hab.ne]⟩
      have : 1 ≤ ∑ p ∈ edgeSet wOne H, 1 * pairInd p.1 p.2 U := by
        have := Finset.single_le_sum (f := fun p : Fin d × Fin d => 1 * pairInd p.1 p.2 U)
          (fun _ _ => mul_nonneg zero_le_one (pairInd_nonneg _ _ _)) hmem
        simpa [pairInd_of_mem ha hb] using this
      linarith [hle1 U hUE, hB0 U, Finset.sum_nonneg fun h0 (_ : h0 ∈ H) => hC0 U h0]
    by_cases h1 : ∃ h0 ∈ U, h0 ∈ H
    swap
    · -- no hub in `U`
      by_cases hk : keep h U E = 0
      · rw [hk]; exact hR0 U
      have h0U := eval_eq_zero_of_keep_ne h U _ E rfl hUE hk
      obtain ⟨a, ha, b, hb, hab, hq⟩ : ∃ a ∈ U, ∃ b ∈ U, a < b ∧ h.q a b ≠ 0 := by
        by_contra hno
        simp only [not_exists, not_and, not_not] at hno
        exact hch (Or.inr (linear_of_no_edges h h0U hno))
      have hmem : (a, b) ∈ edgeSet w E := mem_edgeSet.mpr ⟨hUE ha, hUE hb, hab, by
        show h.w a b ≠ 0
        rw [← q_eq_w h hab]; exact hq⟩
      have he1 : 0 < e := by
        show 0 < edgeCount w E
        rw [← card_edgeSet]; exact card_pos.mpr ⟨_, hmem⟩
      have hdeg : ∀ x ∈ U, 10 * deg w E x ≤ e := by
        intro x hx
        have : x ∉ H := fun hxH => h1 ⟨x, hx, hxH⟩
        simp only [H, mem_filter, not_and, not_le] at this
        exact (this (hUE hx) he1).le
      have hsum : 10 * ∑ x ∈ U, deg w E x ≤ 5 * e := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ U, 10 * deg w E x ≤ ∑ _x ∈ U, e := Finset.sum_le_sum hdeg
          _ = 5 * e := by rw [sum_const, hU5, smul_eq_mul]
      have hsd := edgeCount_le_sdiff w hw U hUE
      have hgap : (e : ℝ) / 2 ≤ edgeCount w (E \ U) := by
        have : 2 * e ≤ 2 * edgeCount w (E \ U) + e := by omega
        have : (2 * e : ℝ) ≤ 2 * edgeCount w (E \ U) + e := by exact_mod_cast this
        linarith
      have hkb : keep h U E ≤ κ2 :=
        (hphi U hUE).trans (three_div_le (by positivity) hgap)
      have : κ2 ≤ ∑ p ∈ edgeSet w E, κ2 * pairInd p.1 p.2 U := by
        have := Finset.single_le_sum (f := fun p : Fin d × Fin d => κ2 * pairInd p.1 p.2 U)
          (fun _ _ => mul_nonneg hκ2 (pairInd_nonneg _ _ _)) hmem
        simpa [pairInd_of_mem ha hb] using this
      linarith [hA0 U, Finset.sum_nonneg fun h0 (_ : h0 ∈ H) => hC0 U h0]
    -- exactly one hub `h0` in `U`
    obtain ⟨h0, h0U, h0H⟩ := h1
    have honly : ∀ a ∈ U, a ∈ H → a = h0 := by
      intro a ha haH
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h2 ⟨a, ha, h0, h0U, hlt, haH, h0H⟩
      · exact h2 ⟨h0, h0U, a, ha, hlt, h0H, haH⟩
    have hCle : ∑ v ∈ H' h0, 1 * pairInd h0 v U + ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U ≤ R U := by
      have := Finset.single_le_sum (f := fun h0 =>
        ∑ v ∈ H' h0, 1 * pairInd h0 v U + ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U)
        (fun h0 _ => hC0 U h0) h0H
      linarith [hA0 U, hB0 U]
    have hC1 : ∀ U, 0 ≤ ∑ v ∈ H' h0, 1 * pairInd h0 v U := fun U =>
      Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (pairInd_nonneg _ _ _)
    have hC2 : ∀ U, 0 ≤ ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U := fun U =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (hκ3 h0) (pairInd_nonneg _ _ _)
    by_cases hb : ∃ v ∈ U.erase h0, v ∈ H' h0
    · -- (b) a second high-degree vertex of `Γ - h0`
      obtain ⟨v, hv, hvH'⟩ := hb
      have : 1 ≤ ∑ v ∈ H' h0, 1 * pairInd h0 v U := by
        have := Finset.single_le_sum (f := fun v => 1 * pairInd h0 v U)
          (fun _ _ => mul_nonneg zero_le_one (pairInd_nonneg _ _ _)) hvH'
        simpa [pairInd_of_mem h0U (mem_of_mem_erase hv)] using this
      linarith [hle1 U hUE, hC2 U]
    by_cases hc : ∃ x ∈ U.erase h0, x ∈ X h0
    · -- (c) `U \ h0` meets the non-isolated vertices of `Γ - h0`, or `y`
      obtain ⟨x, hx, hxX⟩ := hc
      set E' := E.erase h0
      have hU'E' : U.erase h0 ⊆ E' := erase_subset_erase h0 hUE
      have hset : E \ U = E' \ U.erase h0 := by
        ext v; simp only [E', mem_sdiff, mem_erase]
        constructor
        · rintro ⟨hvE, hvU⟩; exact ⟨⟨fun h => hvU (h ▸ h0U), hvE⟩, fun h => hvU h.2⟩
        · rintro ⟨⟨hvh, hvE⟩, hv⟩; exact ⟨hvE, fun hvU => hv ⟨hvh, hvU⟩⟩
      have hm' : ((M' h0).card : ℝ) ≤ 2 * e' h0 := by
        exact_mod_cast card_nonisolated_le w hw E'
      have hsd : e' h0 ≤ edgeCount w (E' \ U.erase h0) + ∑ v ∈ U.erase h0, deg w E' v :=
        edgeCount_le_sdiff w hw (U.erase h0) hU'E'
      have hgap : ((M' h0).card : ℝ) / 4 ≤ edgeCount w (E \ U) := by
        rw [hset]
        rcases Nat.eq_zero_or_pos (e' h0) with he0 | he0
        · have : ((M' h0).card : ℝ) ≤ 0 := by rw [he0] at hm'; simpa using hm'
          have : (0 : ℝ) ≤ edgeCount w (E' \ U.erase h0) := Nat.cast_nonneg _
          linarith
        have hdeg : ∀ v ∈ U.erase h0, 10 * deg w E' v ≤ e' h0 := by
          intro v hv
          have : v ∉ H' h0 := fun hvH => hb ⟨v, hv, hvH⟩
          simp only [H', mem_filter, not_and, not_le] at this
          exact (this (hU'E' hv) he0).le
        have hU4 : (U.erase h0).card = 4 := by rw [card_erase_of_mem h0U, hU5]
        have hsum : 10 * ∑ v ∈ U.erase h0, deg w E' v ≤ 4 * e' h0 := by
          rw [Finset.mul_sum]
          calc ∑ v ∈ U.erase h0, 10 * deg w E' v ≤ ∑ _v ∈ U.erase h0, e' h0 :=
                Finset.sum_le_sum hdeg
            _ = 4 * e' h0 := by rw [sum_const, hU4, smul_eq_mul]
        have : 6 * e' h0 ≤ 10 * edgeCount w (E' \ U.erase h0) := by omega
        have : (6 * e' h0 : ℝ) ≤ 10 * edgeCount w (E' \ U.erase h0) := by exact_mod_cast this
        linarith
      have hkb : keep h U E ≤ κ3 h0 :=
        (hphi U hUE).trans (three_div_le (by positivity) hgap)
      have : κ3 h0 ≤ ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U := by
        have := Finset.single_le_sum (f := fun x => κ3 h0 * pairInd h0 x U)
          (fun _ _ => mul_nonneg (hκ3 h0) (pairInd_nonneg _ _ _)) hxX
        simpa [pairInd_of_mem h0U (mem_of_mem_erase hx)] using this
      linarith [hC1 U]
    -- (a) every other vertex of `U` is isolated in `Γ - h0` and differs from `y`: a star
    by_cases hk : keep h U E = 0
    · rw [hk]; exact hR0 U
    exfalso
    have h0U' := eval_eq_zero_of_keep_ne h U _ E rfl hUE hk
    have hiso : ∀ x ∈ U.erase h0, x ≠ y ∧ ∀ u ∈ E.erase h0, u ≠ x → w u x = 0 := by
      intro x hx
      have hxE' : x ∈ E.erase h0 := erase_subset_erase h0 hUE hx
      have hxX : x ∉ X h0 := fun h => hc ⟨x, hx, h⟩
      simp only [X, mem_filter, not_and, not_or] at hxX
      obtain ⟨hxM, hxy⟩ := hxX hxE'
      refine ⟨hxy, fun u hu hux => ?_⟩
      by_contra hwu
      apply hxM
      simp only [M', mem_filter]
      refine ⟨hxE', card_pos.mpr ⟨u, (mem_nbr w).mpr ⟨hu, hux, hwu⟩⟩⟩
    apply hch
    refine Or.inl (star_of h h0U h0U' (fun a ha b hb hah hbh => ?_) (fun x hx hxh => ?_))
    · by_cases hab : a = b
      · rw [hab]; exact h.w_self b
      have := (hiso a (mem_erase.mpr ⟨hah, ha⟩)).2 b (mem_erase.mpr ⟨hbh, hUE hb⟩) (Ne.symm hab)
      rw [hw] at this; exact this
    · obtain ⟨hxy, hxw⟩ := hiso x (mem_erase.mpr ⟨hxh, hx⟩)
      rw [eval_erase_reflected hr hUE hx, h0U', zero_add]
      unfold betaR
      simp only [hxy, ite_false, zero_add]
      refine Finset.sum_eq_zero fun u hu => ?_
      obtain ⟨huE, huU⟩ := mem_sdiff.mp hu
      exact hxw u (mem_erase.mpr ⟨fun h => huU (h ▸ h0U), huE⟩) (fun h => huU (h ▸ hx))
  -- summing over `U`
  set C := ((E.card - 2).choose 3 : ℕ)
  have hsumR : ∑ U ∈ E.powersetCard 5, R U ≤ (C : ℝ) * 836 := by
    have hA := sum_weighted_le E (edgeSet wOne H) Prod.fst Prod.snd (fun _ => 1)
      (fun _ _ => zero_le_one) (fun p hp => by
        obtain ⟨h1, h2, h3, -⟩ := mem_edgeSet.mp hp
        exact ⟨hHE h1, hHE h2, h3.ne⟩)
    have hB := sum_weighted_le E (edgeSet w E) Prod.fst Prod.snd (fun _ => κ2)
      (fun _ _ => hκ2) (fun p hp => by
        obtain ⟨h1, h2, h3, -⟩ := mem_edgeSet.mp hp
        exact ⟨h1, h2, h3.ne⟩)
    have hC1 : ∀ h0 ∈ H, ∑ U ∈ E.powersetCard 5, ∑ v ∈ H' h0, 1 * pairInd h0 v U ≤ C * 20 := by
      intro h0 hh0
      have := sum_weighted_le E (H' h0) (fun _ => h0) id (fun _ => 1) (fun _ _ => zero_le_one)
        (fun v hv => by
          obtain ⟨hvE', -⟩ := mem_filter.mp hv
          exact ⟨hHE hh0, mem_of_mem_erase hvE', (ne_of_mem_erase hvE').symm⟩)
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (show (H' h0).card ≤ 20 from card_hub_le w hw (E.erase h0))
    have hC2 : ∀ h0 ∈ H, ∑ U ∈ E.powersetCard 5, ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U ≤
        C * 12 := by
      intro h0 hh0
      have := sum_weighted_le E (X h0) (fun _ => h0) id (fun _ => κ3 h0) (fun _ _ => hκ3 h0)
        (fun x hx => by
          obtain ⟨hxE', -⟩ := mem_filter.mp hx
          exact ⟨hHE hh0, mem_of_mem_erase hxE', (ne_of_mem_erase hxE').symm⟩)
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [sum_const, nsmul_eq_mul]
      have hX : (X h0).card ≤ (M' h0).card + 1 := by
        calc (X h0).card ≤ (insert y (M' h0)).card := card_le_card fun x hx => by
              obtain ⟨-, hx⟩ := mem_filter.mp hx
              rcases hx with hx | hx
              · exact mem_insert_of_mem hx
              · rw [hx]; exact mem_insert_self y _
          _ ≤ (M' h0).card + 1 := card_insert_le _ _
      have hX' : ((X h0).card : ℝ) ≤ (M' h0).card + 1 := by exact_mod_cast hX
      simp only [κ3]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hX', Nat.cast_nonneg (α := ℝ) (M' h0).card]
    have hκ2e : ∑ _p ∈ edgeSet w E, κ2 ≤ 6 := by
      rw [sum_const, card_edgeSet, nsmul_eq_mul]
      simp only [κ2]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) e]
    have hA' : ∑ _p ∈ edgeSet wOne H, (1 : ℝ) ≤ 190 := by
      rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast card_edgeSet_wOne hH20
    have hHsum : ∑ h0 ∈ H, (∑ U ∈ E.powersetCard 5, ∑ v ∈ H' h0, 1 * pairInd h0 v U +
        ∑ U ∈ E.powersetCard 5, ∑ x ∈ X h0, κ3 h0 * pairInd h0 x U) ≤ C * 640 := by
      calc _ ≤ ∑ _h0 ∈ H, ((C : ℝ) * 20 + C * 12) :=
            Finset.sum_le_sum fun h0 hh0 => add_le_add (hC1 h0 hh0) (hC2 h0 hh0)
        _ = H.card * ((C : ℝ) * 32) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 20 * ((C : ℝ) * 32) := by
            gcongr; exact_mod_cast hH20
        _ = C * 640 := by ring
    have hC0' : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    simp only [R]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := E.powersetCard 5)
      (t := H)]
    simp only [Finset.sum_add_distrib] at hHsum ⊢
    nlinarith [mul_le_mul_of_nonneg_left hA' hC0', mul_le_mul_of_nonneg_left hκ2e hC0']
  -- the average
  have hm5 : 5 ≤ E.card := by omega
  rw [surv_closed h E.card hm5 E rfl]
  have hchoose := choose_identity E.card (by omega)
  have hpos : (0 : ℝ) < (E.card.choose 5 : ℕ) := by exact_mod_cast Nat.choose_pos hm5
  have hmpos : (0 : ℝ) < (E.card : ℝ) * ((E.card : ℝ) - 1) := by
    have : (6 : ℝ) ≤ E.card := by exact_mod_cast hm
    nlinarith
  rw [div_le_div_iff₀ hpos hmpos]
  have hid : ((E.card : ℝ) * ((E.card : ℝ) - 1)) * C = 20 * (E.card.choose 5 : ℕ) := by
    have h1 : ((E.card * (E.card - 1) * (E.card - 2).choose 3 : ℕ) : ℝ) =
        ((20 * E.card.choose 5 : ℕ) : ℝ) := by rw [hchoose]
    push_cast [Nat.cast_sub (by omega : 1 ≤ E.card)] at h1
    simpa [C] using h1
  calc (∑ U ∈ E.powersetCard 5, keep h U E * (if h.CheapOn U then 0 else 1)) *
        ((E.card : ℝ) * ((E.card : ℝ) - 1))
      ≤ (C * 836) * ((E.card : ℝ) * ((E.card : ℝ) - 1)) := by
        gcongr
        exact (Finset.sum_le_sum hU).trans hsumR
    _ = 16720 * (E.card.choose 5 : ℕ) := by rw [mul_comm, ← mul_assoc, hid]; ring

end ReluMax.Braid

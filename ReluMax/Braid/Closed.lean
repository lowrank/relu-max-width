module

public import ReluMax.Braid.Reduce
public import ReluMax.Braid.PhiFirst

@[expose] public section

/-!
# Survival through the last `5`-set, and reflected neurons as random orders

* `keep g U E`: the probability that removing the elements of `E \ U` from `E` one at a time, in a
  uniformly random order, keeps `g` zero on every set met (`E` and `U` included).
* `surv_closed`: `surv g E = avg_{U ⊆ E, |U| = 5} keep g U E · [g is neither a star nor linear on
  U]`; this is the statement `F(g) = ∑_{U'} Pr(U = U') Pr(V_g | U = U') [Q_g]` of Section 6.4.
* `keep_eq_phi` (paper, Lemma 6.13(b)): for a reflected `h`, with `h(E \ {a}) = c [a = y]`,
  `keep h U E = φ_β(Γ[E \ U])` with the edge weights of `h` and `β = c [· = y]`.
-/

open Finset

namespace ReluMax.Braid

variable {d : ℕ}

/-! ### Peeling one element -/

namespace Quad

lemma w_symm (g : Quad d) (a b : Fin d) : g.w a b = g.w b a := by
  unfold w
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

lemma eval_eq_ite (g : Quad d) (S : Finset (Fin d)) :
    g.eval S = ∑ a ∈ S, g.α a + ∑ a ∈ S, ∑ b ∈ S, if a < b then g.q a b else 0 := by
  simp only [eval, Finset.sum_filter]

lemma eval_insert (g : Quad d) {S : Finset (Fin d)} {z : Fin d} (hz : z ∉ S) :
    g.eval (insert z S) = g.eval S + g.α z + ∑ b ∈ S, g.w z b := by
  rw [eval_eq_ite, eval_eq_ite, sum_insert hz, sum_insert hz, sum_insert hz]
  simp only [lt_self_iff_false, ite_false, zero_add]
  have hcol : ∑ a ∈ S, ∑ b ∈ insert z S, (if a < b then g.q a b else 0) =
      ∑ a ∈ S, (if a < z then g.q a z else 0) +
        ∑ a ∈ S, ∑ b ∈ S, (if a < b then g.q a b else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => sum_insert hz
  have hw : ∑ b ∈ S, g.w z b = ∑ b ∈ S, (if z < b then g.q z b else 0) +
      ∑ a ∈ S, (if a < z then g.q a z else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbz : b ≠ z := fun h => hz (h ▸ hb)
    unfold w
    rcases lt_or_gt_of_ne hbz with h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, not_lt.mpr h.le]
  rw [hcol, hw]
  ring

lemma eval_erase (g : Quad d) {P : Finset (Fin d)} {z : Fin d} (hz : z ∈ P) :
    g.eval (P.erase z) = g.eval P - g.α z - ∑ b ∈ P.erase z, g.w z b := by
  have := g.eval_insert (notMem_erase z P)
  rw [insert_erase hz] at this
  linarith

end Quad

/-! ### Keeping zero down to `U` -/

open scoped Classical in
/-- The probability that removing the elements of `E \ U` from `E` in a uniformly random order
keeps `g` zero on every set met. -/
noncomputable def keep (g : Quad d) (U E : Finset (Fin d)) : ℝ :=
  if g.eval E = 0 then
    (if (E \ U).card = 0 then 1 else (∑ z ∈ (E \ U).attach, keep g U (E.erase z)) / (E \ U).card)
  else 0
termination_by (E \ U).card
decreasing_by
  rw [erase_sdiff_comm]
  exact card_erase_lt_of_mem z.2

lemma keep_of_ne {g : Quad d} {U E : Finset (Fin d)} (h : g.eval E ≠ 0) : keep g U E = 0 := by
  rw [keep]; simp [h]

lemma keep_base {g : Quad d} {U E : Finset (Fin d)} (h0 : g.eval E = 0) (hE : (E \ U).card = 0) :
    keep g U E = 1 := by
  rw [keep]; simp [h0, hE]

lemma keep_step {g : Quad d} {U E : Finset (Fin d)} (h0 : g.eval E = 0) (hE : 0 < (E \ U).card) :
    keep g U E = (∑ z ∈ E \ U, keep g U (E.erase z)) / (E \ U).card := by
  rw [keep]
  simp only [h0, ite_true, hE.ne', ite_false]
  rw [Finset.sum_attach (E \ U) (fun z => keep g U (E.erase z))]

open scoped Classical in
/-- **Survival through the last `5`-set.** -/
theorem surv_closed (g : Quad d) : ∀ n, 5 ≤ n → ∀ (E : Finset (Fin d)), E.card = n →
    surv g E = (∑ U ∈ E.powersetCard 5, keep g U E * (if g.CheapOn U then 0 else 1)) /
      (n.choose 5 : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro E hE
    rw [← hE, powersetCard_self, sum_singleton, hE]
    norm_num
    by_cases h0 : g.eval E = 0
    · rw [keep_base h0 (by simp)]
      by_cases hc : g.CheapOn E
      · rw [surv_base_cheap hE.le hc]; simp [hc]
      · rw [surv_base h0 hE.le hc]; simp [hc]
    · simp [surv_of_ne h0, keep_of_ne h0]
  | succ n hn ih =>
    intro E hE
    by_cases h0 : g.eval E = 0
    swap
    · rw [surv_of_ne h0]
      simp [keep_of_ne h0]
    have hN : ∀ U ∈ E.powersetCard 5, (E \ U).card = n + 1 - 5 := by
      intro U hU
      obtain ⟨hUE, hU5⟩ := mem_powersetCard.mp hU
      rw [card_sdiff_of_subset hUE, hE, hU5]
    set B : Finset (Fin d) → ℝ := fun U => if g.CheapOn U then 0 else 1
    have hL : ∑ z ∈ E, surv g (E.erase z) = (∑ z ∈ E, ∑ U ∈ (E.erase z).powersetCard 5,
        keep g U (E.erase z) * B U) / (n.choose 5 : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun z hz =>
        ih (E.erase z) (by rw [card_erase_of_mem hz, hE]; rfl)
    have hR : ∑ U ∈ E.powersetCard 5, keep g U E * B U = (∑ U ∈ E.powersetCard 5,
        ∑ z ∈ E \ U, keep g U (E.erase z) * B U) / ((n + 1 - 5 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [keep_step h0 (by rw [hN U hU]; omega), hN U hU, div_mul_eq_mul_div, Finset.sum_mul]
    have hswap : ∑ U ∈ E.powersetCard 5, ∑ z ∈ E \ U, keep g U (E.erase z) * B U =
        ∑ z ∈ E, ∑ U ∈ (E.erase z).powersetCard 5, keep g U (E.erase z) * B U :=
      Finset.sum_comm' fun U z => by
        simp only [mem_powersetCard, mem_sdiff, subset_erase]
        tauto
    have hchoose : (n.choose 5 : ℝ) * ((n + 1 : ℕ) : ℝ) =
        ((n + 1 - 5 : ℕ) : ℝ) * ((n + 1).choose 5 : ℝ) := by
      rw [mul_comm ((n + 1 - 5 : ℕ) : ℝ)]
      exact_mod_cast Nat.choose_mul_succ_eq n 5
    rw [surv_step h0 (by omega), hL, hE, hR, hswap, div_div, div_div, hchoose]

/-! ### Reflected neurons -/

/-- The weights `β_v = c [v = y] + ∑_{b ∈ E \ P} w_{bv}` seen by the elements of `P` after the
elements of `E \ P` have been removed. -/
noncomputable def betaR (h : Quad d) (E P : Finset (Fin d)) (y : Fin d) (c : ℝ) : Fin d → ℝ :=
  fun v => (if v = y then c else 0) + ∑ b ∈ E \ P, h.w b v

lemma eval_erase_reflected {h : Quad d} {E P : Finset (Fin d)} {y : Fin d} {c : ℝ}
    (hr : Reflected h E y c) (hPE : P ⊆ E) {z : Fin d} (hz : z ∈ P) :
    h.eval (P.erase z) = h.eval P + betaR h E P y c z := by
  have hzE := hPE hz
  have h1 := h.eval_erase hz
  have h2 := h.eval_erase hzE
  rw [hr.1, hr.2 z hzE] at h2
  have hsplit : ∑ b ∈ E.erase z, h.w z b = ∑ b ∈ E \ P, h.w z b + ∑ b ∈ P.erase z, h.w z b := by
    rw [← Finset.sum_sdiff (erase_subset_erase z hPE)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨hbz, hbE⟩, hb⟩; exact ⟨hbE, fun hbP => hb ⟨hbz, hbP⟩⟩
    · rintro ⟨hbE, hbP⟩; exact ⟨⟨fun hbz => hbP (hbz ▸ hz), hbE⟩, fun h => hbP h.2⟩
  unfold betaR
  simp only [Quad.w_symm h _ z]
  rw [hsplit] at h2
  by_cases hzy : z = y
  · subst hzy; simp only [ite_true] at h2 ⊢; linarith
  · simp only [hzy, ite_false] at h2 ⊢; linarith

lemma betaR_erase {h : Quad d} {E P : Finset (Fin d)} {y : Fin d} {c : ℝ} (hPE : P ⊆ E)
    {z : Fin d} (hz : z ∈ P) :
    betaR h E (P.erase z) y c = fun v => betaR h E P y c v + h.w z v := by
  funext v
  have hset : E \ P.erase z = insert z (E \ P) := by
    ext b
    simp only [mem_sdiff, mem_erase, mem_insert]
    constructor
    · rintro ⟨hbE, hb⟩
      by_cases hbz : b = z
      · exact Or.inl hbz
      · exact Or.inr ⟨hbE, fun hbP => hb ⟨hbz, hbP⟩⟩
    · rintro (rfl | ⟨hbE, hbP⟩)
      · exact ⟨hPE hz, fun h => h.1 rfl⟩
      · exact ⟨hbE, fun h => hbP h.2⟩
  have hzn : z ∉ E \ P := fun h => (mem_sdiff.mp h).2 hz
  unfold betaR
  rw [hset, sum_insert hzn]
  ring

open scoped Classical in
/-- **Reflected neurons are random orders** (paper, Lemma 6.13(b)), from any intermediate set. -/
theorem keep_eq_phi_of {h : Quad d} {E : Finset (Fin d)} {y : Fin d} {c : ℝ}
    (hr : Reflected h E y c) (U : Finset (Fin d)) : ∀ (n : ℕ) (P : Finset (Fin d)),
      (P \ U).card = n → U ⊆ P → P ⊆ E → h.eval P = 0 →
      keep h U P = phi h.w (betaR h E P y c) (P \ U) := by
  intro n
  induction n with
  | zero =>
    intro P hn _ _ h0
    rw [keep_base h0 hn, card_eq_zero.mp hn, phi_empty]
  | succ n ih =>
    intro P hn hUP hPE h0
    rw [keep_step h0 (by omega), phi_first h.w _ _ (P \ U) rfl (card_pos.mp (by omega))]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hzP, hzU⟩ := mem_sdiff.mp hz
    have hval := eval_erase_reflected hr hPE hzP
    rw [h0, zero_add] at hval
    by_cases hb : betaR h E P y c z = 0
    · simp only [hb, ite_true]
      rw [ih (P.erase z) (by rw [erase_sdiff_comm, card_erase_of_mem hz, hn]; rfl)
        (subset_erase.mpr ⟨hUP, hzU⟩) ((erase_subset z P).trans hPE) (by rw [hval, hb]),
        betaR_erase hPE hzP, erase_sdiff_comm]
    · simp only [hb, ite_false]
      exact keep_of_ne (by rw [hval]; exact hb)

open scoped Classical in
theorem keep_eq_phi {h : Quad d} {E : Finset (Fin d)} {y : Fin d} {c : ℝ}
    (hr : Reflected h E y c) {U : Finset (Fin d)} (hU : U ⊆ E) :
    keep h U E = phi h.w (fun v => if v = y then c else 0) (E \ U) := by
  rw [keep_eq_phi_of hr U _ E rfl hU subset_rfl hr.1]
  congr 1
  funext v
  simp [betaR]

end ReluMax.Braid

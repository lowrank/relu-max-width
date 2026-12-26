module

public import ReluMax.Braid.TheoremL

@[expose] public section

/-!
# Flag restriction and the covering by survival events

* `identity_erase` (paper, Lemma 6.7, one step): an identity
  `max_E = lov_E h + ∑_{k ∈ K} c_k σ(lov_E g_k)` restricts to `E \ {z}`, keeping exactly the
  neurons with `g_k(E \ {z}) = 0`. The proof evaluates at `1_{E \ {z}} + ε x'` for two small
  `ε > 0` and compares slopes.
* `surv g E` is the probability that, removing the elements of `E` one at a time in a uniformly
  random order until five remain, `g` vanishes on every set met and is neither a star nor linear
  on the final `5`-set (the event `V_g ∩ Q_g` of Section 6.4, read from the top).
* `one_le_sum_surv`: under an identity on `E` with reduced neurons, `1 ≤ ∑_k surv (g k) E`, by
  Theorem L at the bottom (`exists_not_cheap`).
-/

open Finset

namespace ReluMax.Braid

variable {d : ℕ}

namespace Quad

lemma lovOn_zero (U : Finset (Fin d)) (x : Fin d → ℝ) : (0 : Quad d).lovOn U x = 0 := by
  simp [lovOn, α, q]

lemma lovOn_sum {ι : Type*} (K : Finset ι) (c : ι → ℝ) (g : ι → Quad d) (U : Finset (Fin d))
    (x : Fin d → ℝ) : (∑ k ∈ K, c k • g k).lovOn U x = ∑ k ∈ K, c k * (g k).lovOn U x := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [lovOn_zero]
  | insert k K hk ih => rw [sum_insert hk, sum_insert hk, lovOn_add, lovOn_smul, ih]

end Quad

/-! ### One step of the flag -/

/-- The point `1_{E'} + ε x'` (with the coordinates off `E'` set to `0`). -/
def flagPt (E' : Finset (Fin d)) (ε : ℝ) (x' : Fin d → ℝ) : Fin d → ℝ :=
  fun a => ind E' a * (1 + ε * x' a)

lemma min_flagPt {E' : Finset (Fin d)} {ε : ℝ} (hε : 0 ≤ ε) {x' : Fin d → ℝ}
    (hpos : ∀ a ∈ E', 0 < 1 + ε * x' a) (a b : Fin d) :
    min (flagPt E' ε x' a) (flagPt E' ε x' b) =
      (1 + ε * min (x' a) (x' b)) * (ind E' a * ind E' b) := by
  unfold flagPt ind
  by_cases ha : a ∈ E' <;> by_cases hb : b ∈ E' <;>
    simp only [ha, hb, ite_true, ite_false, one_mul, zero_mul, mul_one, mul_zero]
  · rw [min_add_add_left, mul_min_of_nonneg _ _ hε]
  · exact min_eq_right (hpos a ha).le
  · exact min_eq_left (hpos b hb).le
  · exact min_self 0

theorem lovOn_flagPt (g : Quad d) {E : Finset (Fin d)} {z : Fin d} (x' : Fin d → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hpos : ∀ a ∈ E.erase z, 0 < 1 + ε * x' a) :
    g.lovOn E (flagPt (E.erase z) ε x') = g.eval (E.erase z) + ε * g.lovOn (E.erase z) x' := by
  set E' := E.erase z
  have hsub : E' ⊆ E := erase_subset z E
  have e1 : ∑ a ∈ E, g.α a * flagPt E' ε x' a = ∑ a ∈ E', g.α a + ε * ∑ a ∈ E', g.α a * x' a := by
    have : ∀ a, g.α a * flagPt E' ε x' a = g.α a * (1 + ε * x' a) * ind E' a := fun a => by
      unfold flagPt; ring
    simp only [this]
    rw [sum_mul_ind hsub, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a ∈ E, ∑ b ∈ E with a < b, g.q a b * min (flagPt E' ε x' a) (flagPt E' ε x' b) =
      ∑ a ∈ E', ∑ b ∈ E' with a < b, g.q a b +
        ε * ∑ a ∈ E', ∑ b ∈ E' with a < b, g.q a b * min (x' a) (x' b) := by
    have hm : ∀ a b, g.q a b * min (flagPt E' ε x' a) (flagPt E' ε x' b) =
        g.q a b * (1 + ε * min (x' a) (x' b)) * (ind E' a * ind E' b) := fun a b => by
      rw [min_flagPt hε hpos]; ring
    simp only [hm]
    rw [sum_pairs_ind hsub (fun a b => g.q a b * (1 + ε * min (x' a) (x' b))), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  unfold Quad.lovOn Quad.eval
  rw [e1, e2]
  ring

theorem maxOn_flagPt {E : Finset (Fin d)} {z : Fin d} (hz : z ∈ E) (hE : (E.erase z).Nonempty)
    (x' : Fin d → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hpos : ∀ a ∈ E.erase z, 0 < 1 + ε * x' a) :
    maxOn E (flagPt (E.erase z) ε x') = 1 + ε * maxOn (E.erase z) x' := by
  have hEne : E.Nonempty := ⟨z, hz⟩
  rw [maxOn, dite_eq_left_of_eq_true (eq_true hEne), maxOn, dite_eq_left_of_eq_true (eq_true hE)]
  obtain ⟨a0, ha0⟩ := hE
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · unfold flagPt ind
    by_cases ha : a ∈ E.erase z
    · simp only [ha, ite_true, one_mul]
      have := Finset.le_sup' x' ha
      nlinarith
    · simp only [ha, ite_false, zero_mul]
      have := Finset.le_sup' x' ha0
      nlinarith [hpos a0 ha0]
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' ⟨a0, ha0⟩ x'
    rw [hmax]
    calc 1 + ε * x' a = flagPt (E.erase z) ε x' a := by simp [flagPt, ind, ha]
      _ ≤ _ := Finset.le_sup' _ (mem_of_mem_erase ha)

lemma relu_add_small {e L ε : ℝ} (he : e ≠ 0) (h : |ε * L| < |e|) :
    relu (e + ε * L) = if 0 < e then e + ε * L else 0 := by
  unfold relu
  have h1 := le_abs_self (ε * L)
  have h2 := neg_abs_le (ε * L)
  rcases lt_or_gt_of_ne he with hn | hp
  · rw [abs_of_neg hn] at h
    simp only [not_lt.mpr hn.le, ite_false]
    exact max_eq_right (by linarith)
  · rw [abs_of_pos hp] at h
    simp only [hp, ite_true]
    exact max_eq_left (by linarith)

lemma relu_smul {ε : ℝ} (hε : 0 ≤ ε) (L : ℝ) : relu (ε * L) = ε * relu L := by
  unfold relu
  rw [mul_max_of_nonneg _ _ hε, mul_zero]

/-- **Flag restriction, one step** (paper, Lemma 6.7). -/
theorem identity_erase {ι : Type*} [DecidableEq ι] {E : Finset (Fin d)} {z : Fin d} (hz : z ∈ E)
    (hE : (E.erase z).Nonempty) {K : Finset ι} {c : ι → ℝ} {g : ι → Quad d}
    (hid : Identity E K c g) :
    Identity (E.erase z) (K.filter fun k => (g k).eval (E.erase z) = 0) c g := by
  classical
  obtain ⟨h, hh⟩ := hid
  set E' := E.erase z
  refine ⟨h + ∑ k ∈ K.filter (fun k => 0 < (g k).eval E'), c k • g k, fun x' => ?_⟩
  set e : ι → ℝ := fun k => (g k).eval E'
  set L : ι → ℝ := fun k => (g k).lovOn E' x'
  set B : ℝ := 1 + ∑ a ∈ E', |x' a| + ∑ k ∈ K, |L k| / |e k|
  have hB1 : 0 ≤ ∑ a ∈ E', |x' a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB2 : 0 ≤ ∑ k ∈ K, |L k| / |e k| :=
    Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0 < B := by linarith
  have key : ∀ ε, 0 < ε → ε * B ≤ 1 → 1 + ε * maxOn E' x' =
      (h.eval E' + ∑ k ∈ K, c k * (if 0 < e k then e k else 0)) + ε * (h.lovOn E' x' +
        ∑ k ∈ K, c k * ((if 0 < e k then L k else 0) + (if e k = 0 then relu (L k) else 0))) := by
    intro ε hε hεB
    have hx : ∀ a ∈ E', ε * |x' a| < 1 := by
      intro a ha
      have : |x' a| ≤ ∑ a ∈ E', |x' a| :=
        Finset.single_le_sum (f := fun a => |x' a|) (fun _ _ => abs_nonneg _) ha
      nlinarith
    have hpos : ∀ a ∈ E', 0 < 1 + ε * x' a := by
      intro a ha
      have h1 := hx a ha
      have h2 : -(ε * |x' a|) ≤ ε * x' a := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
      linarith
    have hk : ∀ k ∈ K, e k ≠ 0 → |ε * L k| < |e k| := by
      intro k hk hek
      have hle : |L k| / |e k| ≤ ∑ k ∈ K, |L k| / |e k| :=
        Finset.single_le_sum (f := fun k => |L k| / |e k|)
          (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hk
      have hepos : 0 < |e k| := abs_pos.mpr hek
      have : ε * (|L k| / |e k|) < 1 := by nlinarith
      rw [abs_mul, abs_of_pos hε]
      rw [mul_div_assoc', div_lt_one hepos] at this
      exact this
    have hid := hh (flagPt E' ε x')
    rw [maxOn_flagPt hz hE x' hε.le hpos, lovOn_flagPt h x' hε.le hpos,
      Finset.sum_congr rfl fun k _ => by rw [lovOn_flagPt (g k) x' hε.le hpos]] at hid
    have hterm : ∀ k ∈ K, c k * relu ((g k).eval E' + ε * (g k).lovOn E' x') =
        c k * (if 0 < e k then e k else 0) +
          ε * (c k * ((if 0 < e k then L k else 0) + (if e k = 0 then relu (L k) else 0))) := by
      intro k hkK
      by_cases hek : e k = 0
      · have h0 : (g k).eval E' = 0 := hek
        rw [h0, zero_add, relu_smul hε.le]
        simp only [hek, lt_irrefl, ite_false, ite_true, zero_add, mul_zero, L]
        ring
      · have hr := relu_add_small hek (hk k hkK hek)
        have hek' : (g k).eval E' ≠ 0 := hek
        simp only [e, L] at hr ⊢
        rw [hr]
        simp only [hek', ite_false, add_zero]
        split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hid
    linarith
  have k1 := key (1 / B) (by positivity) (by rw [div_mul_cancel₀ _ hB.ne'])
  have k2 := key (1 / B / 2) (by positivity) (by
    rw [div_div, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith)
  have hMeq : maxOn E' x' = h.lovOn E' x' +
      ∑ k ∈ K, c k * ((if 0 < e k then L k else 0) + (if e k = 0 then relu (L k) else 0)) := by
    have : 1 / B / 2 * (maxOn E' x' - (h.lovOn E' x' + ∑ k ∈ K,
        c k * ((if 0 < e k then L k else 0) + (if e k = 0 then relu (L k) else 0)))) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  show maxOn E' x' = (h + ∑ k ∈ K.filter (fun k => 0 < e k), c k • g k).lovOn E' x' +
    ∑ k ∈ K.filter (fun k => e k = 0), c k * relu (L k)
  rw [Quad.lovOn_add, Quad.lovOn_sum, Finset.sum_filter, Finset.sum_filter, hMeq]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  ring

/-! ### Survival -/

open scoped Classical in
/-- The survival probability `F_E(g)` of `g`, computed from the top: it is `0` unless
`g(E) = 0`; on a `5`-set it is `1` exactly when `g` is neither a star nor linear; above, it is the
average over the first element removed. -/
noncomputable def surv (g : Quad d) (E : Finset (Fin d)) : ℝ :=
  if g.eval E = 0 then
    (if E.card ≤ 5 then (if g.CheapOn E then 0 else 1)
     else (∑ z ∈ E.attach, surv g (E.erase z)) / E.card)
  else 0
termination_by E.card
decreasing_by exact Finset.card_erase_lt_of_mem z.2

lemma surv_of_ne {g : Quad d} {E : Finset (Fin d)} (h : g.eval E ≠ 0) : surv g E = 0 := by
  rw [surv]; simp [h]

lemma surv_base {g : Quad d} {E : Finset (Fin d)} (h0 : g.eval E = 0) (hE : E.card ≤ 5)
    (hc : ¬ g.CheapOn E) : surv g E = 1 := by
  rw [surv]; simp [h0, hE, hc]

lemma surv_base_cheap {g : Quad d} {E : Finset (Fin d)} (hE : E.card ≤ 5) (hc : g.CheapOn E) :
    surv g E = 0 := by
  rw [surv]; simp [hE, hc]

lemma surv_step {g : Quad d} {E : Finset (Fin d)} (h0 : g.eval E = 0) (hE : 5 < E.card) :
    surv g E = (∑ z ∈ E, surv g (E.erase z)) / E.card := by
  rw [surv]
  simp only [h0, ite_true, not_le.mpr hE, ite_false]
  rw [Finset.sum_attach E (fun z => surv g (E.erase z))]

lemma surv_nonneg (g : Quad d) : ∀ (n : ℕ) (E : Finset (Fin d)), E.card = n → 0 ≤ surv g E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn
  by_cases h0 : g.eval E = 0
  · by_cases hE : E.card ≤ 5
    · by_cases hc : g.CheapOn E
      · rw [surv_base_cheap hE hc]
      · rw [surv_base h0 hE hc]; exact zero_le_one
    · rw [surv_step h0 (not_le.mp hE)]
      refine div_nonneg (Finset.sum_nonneg fun z hz => ?_) (Nat.cast_nonneg _)
      exact ih _ (by rw [← hn]; exact card_erase_lt_of_mem hz) _ rfl
  · rw [surv_of_ne h0]

lemma surv_le_one (g : Quad d) : ∀ (n : ℕ) (E : Finset (Fin d)), E.card = n → surv g E ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn
  by_cases h0 : g.eval E = 0
  · by_cases hE : E.card ≤ 5
    · by_cases hc : g.CheapOn E
      · rw [surv_base_cheap hE hc]; exact zero_le_one
      · rw [surv_base h0 hE hc]
    · rw [surv_step h0 (not_le.mp hE)]
      have hpos : (0 : ℝ) < E.card := by exact_mod_cast (by omega : 0 < E.card)
      rw [div_le_one hpos]
      calc ∑ z ∈ E, surv g (E.erase z) ≤ ∑ _z ∈ E, (1 : ℝ) :=
            Finset.sum_le_sum fun z hz =>
              ih _ (by rw [← hn]; exact card_erase_lt_of_mem hz) _ rfl
        _ = E.card := by simp
  · rw [surv_of_ne h0]; exact zero_le_one

/-- **The survival events cover** (paper, proof of Theorem 6.2 from Theorem 6.10). -/
theorem one_le_sum_surv {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ), 5 ≤ n → ∀ (E : Finset (Fin d)), E.card = n → ∀ (K : Finset ι) (c : ι → ℝ)
      (g : ι → Quad d), Identity E K c g → (∀ k ∈ K, (g k).eval E = 0) →
      1 ≤ ∑ k ∈ K, surv (g k) E := by
  classical
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro E hE K c g hid hred
    obtain ⟨k, hk, hc⟩ := exists_not_cheap hE hid
    calc (1 : ℝ) = surv (g k) E := (surv_base (hred k hk) hE.le hc).symm
      _ ≤ ∑ k ∈ K, surv (g k) E :=
        Finset.single_le_sum (f := fun k => surv (g k) E)
          (fun k _ => surv_nonneg (g k) _ E rfl) hk
  | succ n hn ih =>
    intro E hE K c g hid hred
    have hstep : ∀ z ∈ E, 1 ≤ ∑ k ∈ K, surv (g k) (E.erase z) := by
      intro z hz
      have hcard : (E.erase z).card = n := by rw [card_erase_of_mem hz, hE]; rfl
      have hne : (E.erase z).Nonempty := card_pos.mp (by omega)
      have h1 := ih (E.erase z) hcard _ c g (identity_erase hz hne hid)
        (fun k hk => (mem_filter.mp hk).2)
      rwa [Finset.sum_filter_of_ne fun k _ hk => by
        by_contra h0; exact hk (surv_of_ne h0)] at h1
    have hpos : (0 : ℝ) < E.card := by exact_mod_cast (by omega : 0 < E.card)
    rw [Finset.sum_congr rfl fun k hk => surv_step (hred k hk) (by omega), ← Finset.sum_div,
      Finset.sum_comm, le_div_iff₀ hpos]
    calc (1 : ℝ) * E.card = ∑ _z ∈ E, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum hstep

end ReluMax.Braid

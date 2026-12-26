module

public import ReluMax.Braid.Cert
public import ReluMax.Braid.Fold

@[expose] public section

/-!
# Stars and linear neurons are not enough (paper, Theorem 6.8)

If `max_U = lov_U h + ∑_k c_k σ(lov_U g_k)` on `ℝ^d` for a `5`-set `U`, then some `g_k` is neither
a star nor linear on `U`.

The proof: Möbius coefficients at `U` of the identity at the indicator vectors give
`1 = ∑_k c_k cont(g_k)` (`sum_cont_eq_one`); for cheap `g_k`, `cont(g_k) = ∑_π Y(v_{g_k}(π))`
(`contOn_eq_chainSum`); on each chamber the identity makes `∑_k c_k max(⟨y, v_{g_k}(π)⟩, 0)` linear
for `y ≥ 0`, so the fold lemma gives `∑_k c_k Y(v_{g_k}(π)) = 0`.
-/

open Finset

namespace ReluMax.Braid

variable {d : ℕ}

/-! ### Linear algebra of quadratic set functions -/

namespace Quad

lemma eval_add (g g' : Quad d) (S : Finset (Fin d)) : (g + g').eval S = g.eval S + g'.eval S := by
  simp only [eval, α, q, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
  ring

lemma eval_smul (t : ℝ) (g : Quad d) (S : Finset (Fin d)) : (t • g).eval S = t * g.eval S := by
  simp only [eval, α, q, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]

lemma lovOn_add (g g' : Quad d) (U : Finset (Fin d)) (x : Fin d → ℝ) :
    (g + g').lovOn U x = g.lovOn U x + g'.lovOn U x := by
  simp only [lovOn, α, q, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

lemma lovOn_smul (t : ℝ) (g : Quad d) (U : Finset (Fin d)) (x : Fin d → ℝ) :
    (t • g).lovOn U x = t * g.lovOn U x := by
  simp only [lovOn, α, q, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

end Quad

/-! ### Lovász extensions along chains -/

/-- The indicator vector of `S`. -/
def ind (S : Finset (Fin d)) : Fin d → ℝ := fun a => if a ∈ S then 1 else 0

lemma sum_mul_ind {U T : Finset (Fin d)} (hT : T ⊆ U) (f : Fin d → ℝ) :
    ∑ a ∈ U, f a * ind T a = ∑ a ∈ T, f a := by
  simp only [ind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT]

lemma sum_pairs_ind {U T : Finset (Fin d)} (hT : T ⊆ U) (f : Fin d → Fin d → ℝ) :
    ∑ a ∈ U, ∑ b ∈ U with a < b, f a b * (ind T a * ind T b) =
      ∑ a ∈ T, ∑ b ∈ T with a < b, f a b := by
  have hin : ∀ a, ∑ b ∈ U with a < b, f a b * (ind T a * ind T b) =
      (∑ b ∈ T with a < b, f a b) * ind T a := by
    intro a
    have hsub : T.filter (a < ·) ⊆ U.filter (a < ·) := Finset.filter_subset_filter _ hT
    have : ∀ b ∈ U.filter (a < ·), f a b * (ind T a * ind T b) =
        (f a b * ind T a) * ind (T.filter (a < ·)) b := by
      intro b hb
      have hab := (mem_filter.mp hb).2
      simp only [ind, mem_filter, hab, and_true]
      ring
    rw [Finset.sum_congr rfl this, sum_mul_ind hsub, Finset.sum_mul]
  simp only [hin]
  exact sum_mul_ind hT _

lemma comparable_of_monotone {m : ℕ} {S : Fin m → Finset (Fin d)} (hS : Monotone S)
    (a b : Fin d) : (∀ i, a ∈ S i → b ∈ S i) ∨ (∀ i, b ∈ S i → a ∈ S i) := by
  by_contra h
  simp only [not_or, not_forall] at h
  obtain ⟨⟨i, hai, hbi⟩, ⟨j, hbj, haj⟩⟩ := h
  rcases le_total i j with hij | hji
  · exact haj (hS hij hai)
  · exact hbi (hS hji hbj)

/-- The point `∑_i y_i 1_{S_i}`. -/
def chainPt {m : ℕ} (S : Fin m → Finset (Fin d)) (y : Fin m → ℝ) : Fin d → ℝ :=
  fun a => ∑ i, y i * ind (S i) a

lemma min_chainPt {m : ℕ} {S : Fin m → Finset (Fin d)} (hS : Monotone S) {y : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (a b : Fin d) :
    min (chainPt S y a) (chainPt S y b) = ∑ i, y i * (ind (S i) a * ind (S i) b) := by
  rcases comparable_of_monotone hS a b with h | h
  · have hle : chainPt S y a ≤ chainPt S y b := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hy i)
      by_cases ha : a ∈ S i
      · simp [ind, ha, h i ha]
      · by_cases hb : b ∈ S i <;> simp [ind, ha, hb]
    rw [min_eq_left hle]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : a ∈ S i
    · simp [ind, ha, h i ha]
    · simp [ind, ha]
  · have hle : chainPt S y b ≤ chainPt S y a := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hy i)
      by_cases hb : b ∈ S i
      · simp [ind, hb, h i hb]
      · by_cases ha : a ∈ S i <;> simp [ind, ha, hb]
    rw [min_eq_right hle]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hb : b ∈ S i
    · simp [ind, hb, h i hb]
    · simp [ind, hb]

/-- The Lovász extension of a quadratic along a chain: `lov_U g (∑ y_i 1_{S_i}) = ∑ y_i g(S_i)`. -/
theorem lovOn_chainPt (g : Quad d) (U : Finset (Fin d)) {m : ℕ} {S : Fin m → Finset (Fin d)}
    (hS : Monotone S) (hSU : ∀ i, S i ⊆ U) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    g.lovOn U (chainPt S y) = ∑ i, y i * g.eval (S i) := by
  unfold Quad.lovOn
  simp only [min_chainPt hS hy]
  have e1 : ∑ a ∈ U, g.α a * chainPt S y a = ∑ i, y i * ∑ a ∈ S i, g.α a := by
    have h : ∀ i, y i * ∑ a ∈ S i, g.α a = ∑ a ∈ U, g.α a * (y i * ind (S i) a) := by
      intro i
      rw [← sum_mul_ind (hSU i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => h i]
    simp only [chainPt, Finset.mul_sum]
    exact Finset.sum_comm
  have e2 : ∑ a ∈ U, ∑ b ∈ U with a < b, g.q a b * ∑ i, y i * (ind (S i) a * ind (S i) b) =
      ∑ i, y i * ∑ a ∈ S i, ∑ b ∈ S i with a < b, g.q a b := by
    have h : ∀ i, y i * ∑ a ∈ S i, ∑ b ∈ S i with a < b, g.q a b =
        ∑ a ∈ U, ∑ b ∈ U with a < b, y i * (g.q a b * (ind (S i) a * ind (S i) b)) := by
      intro i
      rw [← sum_pairs_ind (hSU i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun i (_ : i ∈ univ) => h i]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Quad.eval, mul_add]

lemma lovOn_ind (g : Quad d) {U S : Finset (Fin d)} (hS : S ⊆ U) :
    g.lovOn U (ind S) = g.eval S := by
  have hpt : chainPt (fun _ : Fin 1 => S) (fun _ => 1) = ind S := by
    funext a; simp [chainPt]
  have h := lovOn_chainPt g U (S := fun _ : Fin 1 => S) (fun _ _ _ => le_rfl) (fun _ => hS)
    (y := fun _ => 1) (fun _ => zero_le_one)
  rw [hpt] at h
  simpa using h

lemma maxOn_chainPt {U : Finset (Fin d)} {m : ℕ} {S : Fin m → Finset (Fin d)}
    {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) {a0 : Fin d} (ha0 : ∀ i, a0 ∈ S i)
    (ha0U : a0 ∈ U) : maxOn U (chainPt S y) = ∑ i, y i := by
  have hval : chainPt S y a0 = ∑ i, y i := by simp [chainPt, ind, ha0]
  have hle : ∀ a, chainPt S y a ≤ ∑ i, y i := fun a =>
    Finset.sum_le_sum fun i _ => by
      by_cases ha : a ∈ S i <;> simp [ind, ha, hy i]
  rw [maxOn, dite_eq_left_of_eq_true (eq_true ⟨a0, ha0U⟩)]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => hle a) ?_
  rw [← hval]
  exact Finset.le_sup' _ ha0U

lemma maxOn_ind {U S : Finset (Fin d)} (hS : S ⊆ U) (hU : U.Nonempty) :
    maxOn U (ind S) = if S.Nonempty then 1 else 0 := by
  rw [maxOn, dite_eq_left_of_eq_true (eq_true hU)]
  split_ifs with hne
  · obtain ⟨a, ha⟩ := hne
    refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) ?_
    · unfold ind; split_ifs <;> norm_num
    · calc (1 : ℝ) = ind S a := by simp [ind, ha]
        _ ≤ _ := Finset.le_sup' _ (hS ha)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine le_antisymm (Finset.sup'_le _ _ fun b _ => by simp [ind]) ?_
    obtain ⟨a, ha⟩ := hU
    calc (0 : ℝ) = ind ∅ a := by simp [ind]
      _ ≤ _ := Finset.le_sup' _ ha

/-! ### Möbius coefficients -/

lemma sum_powerset_superset {U T : Finset (Fin d)} {u0 : Fin d} (hu0 : u0 ∈ U) (hu0T : u0 ∉ T) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (if T ⊆ S then 1 else 0) = 0 := by
  set U' := U.erase u0
  have hU : U = insert u0 U' := (Finset.insert_erase hu0).symm
  have hu0U' : u0 ∉ U' := Finset.notMem_erase u0 U
  have hcard : U.card = U'.card + 1 := by rw [hU, Finset.card_insert_of_notMem hu0U']
  rw [hcard, hU, Finset.sum_powerset_insert hu0U', ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS' : S ⊆ U' := Finset.mem_powerset.mp hS
  have hu0S : u0 ∉ S := fun h => hu0U' (hS' h)
  have hle : S.card ≤ U'.card := Finset.card_le_card hS'
  simp only [Finset.card_insert_of_notMem hu0S, Finset.subset_insert_iff_of_notMem hu0T]
  rw [show U'.card + 1 - S.card = (U'.card - S.card) + 1 by omega,
    show U'.card + 1 - (S.card + 1) = U'.card - S.card by omega, pow_succ]
  ring

/-- Quadratic set functions have vanishing top Möbius coefficient on sets of size `≥ 3`. -/
theorem mobius_quad (g : Quad d) {U : Finset (Fin d)} (hU : 3 ≤ U.card) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * g.eval S = 0 := by
  have hexp : ∀ S ∈ U.powerset, g.eval S =
      ∑ a ∈ U, g.α a * (if {a} ⊆ S then 1 else 0) +
      ∑ a ∈ U, ∑ b ∈ U with a < b, g.q a b * (if {a, b} ⊆ S then 1 else 0) := by
    intro S hS
    have hSU := Finset.mem_powerset.mp hS
    have h1 : ∀ a, (if {a} ⊆ S then (1 : ℝ) else 0) = ind S a := fun a => by
      simp [ind, Finset.singleton_subset_iff]
    have h2 : ∀ a b, (if {a, b} ⊆ S then (1 : ℝ) else 0) = ind S a * ind S b := fun a b => by
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp [ind, ha, hb, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    simp only [h1, h2]
    rw [sum_mul_ind hSU, sum_pairs_ind hSU]
    rfl
  have hzero : ∀ T : Finset (Fin d), T.card < U.card →
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (if T ⊆ S then 1 else 0) = 0 := by
    intro T hT
    obtain ⟨u0, hu0, hu0T⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
    exact sum_powerset_superset hu0 hu0T
  have key : ∀ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * g.eval S =
      ∑ a ∈ U, g.α a * ((-1 : ℝ) ^ (U.card - S.card) * if {a} ⊆ S then 1 else 0) +
      ∑ a ∈ U, ∑ b ∈ U with a < b,
        g.q a b * ((-1 : ℝ) ^ (U.card - S.card) * if {a, b} ⊆ S then 1 else 0) := by
    intro S hS
    rw [hexp S hS, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∑ S ∈ U.powerset, ∑ a ∈ U,
      g.α a * ((-1 : ℝ) ^ (U.card - S.card) * if {a} ⊆ S then 1 else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum, hzero {a} (by rw [Finset.card_singleton]; omega), mul_zero]
  have h2 : ∑ S ∈ U.powerset, ∑ a ∈ U, ∑ b ∈ U with a < b,
      g.q a b * ((-1 : ℝ) ^ (U.card - S.card) * if {a, b} ⊆ S then 1 else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum, hzero {a, b} (lt_of_le_of_lt Finset.card_le_two (by omega)), mul_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, h1, h2, add_zero]

/-- The top Möbius coefficient of `OR` on a `5`-set is `1`. -/
lemma mobius_or {U : Finset (Fin d)} (hU : U.card = 5) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (if S.Nonempty then 1 else 0) = 1 := by
  obtain ⟨u0, hu0⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have h0 := sum_powerset_superset (T := ∅) hu0 (Finset.notMem_empty u0)
  simp only [Finset.empty_subset, ite_true, mul_one] at h0
  have hsplit : ∀ S : Finset (Fin d), (if S.Nonempty then (1 : ℝ) else 0) =
      1 - (if S = ∅ then 1 else 0) := by
    intro S
    by_cases h : S = ∅
    · simp [h]
    · simp [h, Finset.nonempty_iff_ne_empty.mpr h]
  simp only [hsplit, mul_sub, mul_one, Finset.sum_sub_distrib, h0, zero_sub, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' U.powerset ∅]
  norm_num [hU]

/-! ### The certificate is homogeneous and vanishes on non-mixed vectors -/

lemma kappa24_nonneg : ∀ a b c : SignType, a ≠ .neg → b ≠ .neg → c ≠ .neg → kappa24 a b c = 0 := by
  decide

lemma sign_ne_neg {x : ℝ} (hx : 0 ≤ x) : SignType.sign x ≠ .neg := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, sign_zero]; decide
  · rw [sign_pos h]; decide

theorem Ycert_smul (t : ℝ) (v : Fin 4 → ℝ) : Ycert (t • v) = |t| * Ycert v := by
  unfold Ycert
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  by_cases hv : v 0 = 0
  · simp [hv]
  · have hsign : ∀ j : Fin 4, SignType.sign (t * v 0 * (t * v j)) = SignType.sign (v 0 * v j) := by
      intro j
      rw [show t * v 0 * (t * v j) = (t * t) * (v 0 * v j) by ring, sign_mul,
        sign_pos (mul_self_pos.mpr ht), one_mul]
    simp only [mul_eq_zero, ht, hv, or_self, ite_false, hsign, abs_mul]
    ring

theorem Ycert_not_mixed (v : Fin 4 → ℝ) (hv : ¬ Fold.Mixed v) : Ycert v = 0 := by
  unfold Ycert
  split_ifs with h0
  · rfl
  · have hnn : ∀ j, 0 ≤ v 0 * v j := by
      intro j
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have : v j ≤ 0 := by
          by_contra hj; exact hv ⟨⟨j, lt_of_not_ge hj⟩, ⟨0, hneg⟩⟩
        nlinarith
      · have : 0 ≤ v j := by
          by_contra hj; exact hv ⟨⟨0, hpos⟩, ⟨j, lt_of_not_ge hj⟩⟩
        nlinarith
    rw [kappa24_nonneg _ _ _ (sign_ne_neg (hnn 1)) (sign_ne_neg (hnn 2)) (sign_ne_neg (hnn 3))]
    simp

/-! ### Theorem L -/

lemma finset_sum_list_sum {ι α : Type*} (K : Finset ι) (c : ι → ℝ) (l : List α)
    (F : ι → α → ℝ) :
    ∑ k ∈ K, c k * (l.map (F k)).sum = (l.map fun x => ∑ k ∈ K, c k * F k x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

/-- The identity at the indicator vectors, summed with Möbius signs: `1 = ∑_k c_k cont(g_k)`. -/
theorem sum_cont_eq_one {ι : Type*} {U : Finset (Fin d)} (hU : U.card = 5) {K : Finset ι}
    {c : ι → ℝ} {g : ι → Quad d} (hid : Identity U K c g) :
    ∑ k ∈ K, c k * (g k).contOn U = 1 := by
  obtain ⟨h, hh⟩ := hid
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hSid : ∀ S ∈ U.powerset, (if S.Nonempty then (1 : ℝ) else 0) =
      h.eval S + ∑ k ∈ K, c k * relu ((g k).eval S) := by
    intro S hS
    have := hh (ind S)
    rwa [maxOn_ind (Finset.mem_powerset.mp hS) hUne, lovOn_ind h (Finset.mem_powerset.mp hS),
      Finset.sum_congr rfl fun k _ => by rw [lovOn_ind (g k) (Finset.mem_powerset.mp hS)]] at this
  have h1 := mobius_or hU
  rw [Finset.sum_congr rfl fun S hS => by rw [hSid S hS]] at h1
  have hq := mobius_quad h (U := U) (by omega)
  have hexp : ∀ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
      (h.eval S + ∑ k ∈ K, c k * relu ((g k).eval S)) =
      (-1 : ℝ) ^ (U.card - S.card) * h.eval S +
      ∑ k ∈ K, c k * ((-1 : ℝ) ^ (U.card - S.card) * relu ((g k).eval S)) := by
    intro S _
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, hq, zero_add, Finset.sum_comm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Quad.contOn, Finset.mul_sum]

lemma chainSet_mono (U : Finset (Fin d)) (hU : U.card = 5) (l : List (Fin 5)) :
    Monotone fun i : Fin 4 => chainSet U hU l (i.val + 1) := by
  intro i j hij
  apply Finset.map_subset_map.mpr
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  exact List.take_subset_take_left l (by simp only [Fin.le_def] at hij; omega) hx

lemma chainSet_subset (U : Finset (Fin d)) (hU : U.card = 5) (l : List (Fin 5)) (i : ℕ) :
    chainSet U hU l i ⊆ U := by
  intro x hx
  simp only [chainSet, Finset.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem U hU j

/-- On each chamber, the identity forces `∑_k c_k Y(v_{g_k}(π)) = 0`. -/
theorem sum_Ycert_chain {ι : Type*} [DecidableEq ι] {U : Finset (Fin d)} (hU : U.card = 5)
    {K : Finset ι} {c : ι → ℝ} {g : ι → Quad d} (hid : Identity U K c g) {l : List (Fin 5)}
    (hl : l ∈ perms5) : ∑ k ∈ K, c k * Ycert (chainVec (g k) U hU l) = 0 := by
  obtain ⟨h, hh⟩ := hid
  obtain ⟨x0, l', rfl⟩ : ∃ x0 l', l = x0 :: l' := by
    have hlen := ((Cert.mem_perms5 l).mp hl).length_eq
    match l, hlen with
    | x0 :: l', _ => exact ⟨x0, l', rfl⟩
  set S : Fin 4 → Finset (Fin d) := fun i => chainSet U hU (x0 :: l') (i.val + 1)
  have hSm : Monotone S := chainSet_mono U hU _
  have hSU : ∀ i, S i ⊆ U := fun i => chainSet_subset U hU _ _
  have ha0 : ∀ i, (U.orderEmbOfFin hU) x0 ∈ S i := by
    intro i
    simp only [S, chainSet, Finset.mem_map, List.mem_toFinset]
    exact ⟨x0, by simp [List.take_succ_cons], rfl⟩
  apply Fold.fold Ycert Ycert_smul Ycert_not_mixed K c
  refine ⟨fun i => 1 - h.eval (S i), fun y hy => ?_⟩
  have hid := hh (chainPt S y)
  rw [maxOn_chainPt hy ha0 (hSU 0 (ha0 0)), lovOn_chainPt h U hSm hSU hy] at hid
  have hv : ∀ k, (g k).lovOn U (chainPt S y) = Fold.dot y (chainVec (g k) U hU (x0 :: l')) := by
    intro k
    rw [lovOn_chainPt (g k) U hSm hSU hy]
    rfl
  simp only [hv, relu, Fold.dot] at hid
  simp only [Fold.dot, mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

/-- **Paper, Theorem 6.8.** If `max_U = lov_U h + ∑_k c_k σ(lov_U g_k)` for a `5`-set `U`, then some
`g_k` is neither a star nor linear on `U`. -/
theorem exists_not_cheap {ι : Type*} [DecidableEq ι] {U : Finset (Fin d)} (hU : U.card = 5)
    {K : Finset ι} {c : ι → ℝ} {g : ι → Quad d} (hid : Identity U K c g) :
    ∃ k ∈ K, ¬ (g k).CheapOn U := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have h1 := sum_cont_eq_one hU hid
  rw [Finset.sum_congr rfl fun k hk => by rw [contOn_eq_chainSum (g k) U hU (hall k hk)]] at h1
  simp only [chainSum] at h1
  rw [finset_sum_list_sum] at h1
  rw [List.sum_eq_zero fun x hx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact sum_Ycert_chain hU hid hl] at h1
  exact zero_ne_one h1

end ReluMax.Braid

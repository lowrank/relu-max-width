module

public import ReluMax.Braid.CertCheck

@[expose] public section

/-!
# Soundness of the certificate checker

For `w : Fin 4 → ℝ` and the two families `famG .star w`, `famG .lin w` of set functions on
`Fin 5`, we show that a successful run of `check` on a sign tree proves
`cont5 G = chain5 G` for every `w` in the cone of the family.
-/

open Finset

namespace ReluMax.Braid.Cert

/-! ### Real dot products -/

namespace V4

/-- The real dot product with `w : Fin 4 → ℝ`. -/
def dot (v : V4) (w : Fin 4 → ℝ) : ℝ := v.a * w 0 + v.b * w 1 + v.c * w 2 + v.d * w 3

variable (w : Fin 4 → ℝ)

@[simp] lemma dot_zero : (0 : V4).dot w = 0 := by simp [dot, zero_def]

lemma dot_add (u v : V4) : (u + v).dot w = u.dot w + v.dot w := by
  simp only [dot, add_def]; push_cast; ring

lemma dot_sub (u v : V4) : (u - v).dot w = u.dot w - v.dot w := by
  simp only [dot, sub_def]; push_cast; ring

lemma dot_smul (k : Int) (v : V4) : (smul k v).dot w = k * v.dot w := by
  simp only [dot, smul]; push_cast; ring

lemma dot_sum {α : Type*} (l : List α) (f : α → V4) :
    (l.map f).sum.dot w = (l.map fun x => (f x).dot w).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, dot_add, ih]

lemma eq_of_dot {u v : V4} (h : u = v) : u.dot w = v.dot w := by rw [h]

end V4

open V4

/-- `w(T) = ∑_{i ∈ T} w i` for a `4`-bit mask `T`. -/
def wsum (w : Fin 4 → ℝ) (t : Nat) : ℝ := (bits t).dot w

@[simp] lemma wsum_zero (w : Fin 4 → ℝ) : wsum w 0 = 0 := by
  simp [wsum, bits, bit, dot]

/-- The sign of a real number, as an integer. -/
noncomputable def sgnR (x : ℝ) : Int := if 0 < x then 1 else if x < 0 then -1 else 0

lemma sgnR_pos {x : ℝ} (h : 0 < x) : sgnR x = 1 := by simp [sgnR, h]

lemma sgnR_neg {x : ℝ} (h : x < 0) : sgnR x = -1 := by simp [sgnR, h, not_lt.mpr h.le]

@[simp] lemma sgnR_zero : sgnR 0 = 0 := by simp [sgnR]

/-- The integers `-1`, `0`, `1`. -/
def IsUnitSign (e : Int) : Prop := e = 0 ∨ e = 1 ∨ e = -1

lemma pos_iff_of_unit {e : Int} (he : IsUnitSign e) (x : ℝ) :
    0 < e * sgnR x ↔ 0 < (e : ℝ) * x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sgnR_neg hx]; rcases he with rfl | rfl | rfl <;> simp <;> linarith
  · simp
  · rw [sgnR_pos hx]; rcases he with rfl | rfl | rfl <;> simp <;> linarith

lemma relu_unit {e : Int} (he : IsUnitSign e) (x : ℝ) :
    relu ((e : ℝ) * x) = if 0 < e * sgnR x then (e : ℝ) * x else 0 := by
  rw [relu]
  split_ifs with h
  · exact max_eq_left ((pos_iff_of_unit he x).mp h).le
  · exact max_eq_right (not_lt.mp (fun h' => h ((pos_iff_of_unit he x).mpr h')))

lemma sgnR_mul (x y : ℝ) : sgnR (x * y) = sgnR x * sgnR y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;> try simp only [zero_mul, mul_zero, sgnR_zero]
  · rw [sgnR_pos (mul_pos_of_neg_of_neg hx hy), sgnR_neg hx, sgnR_neg hy]; rfl
  · rw [sgnR_neg (mul_neg_of_neg_of_pos hx hy), sgnR_neg hx, sgnR_pos hy]; rfl
  · rw [sgnR_neg (mul_neg_of_pos_of_neg hx hy), sgnR_pos hx, sgnR_neg hy]; rfl
  · rw [sgnR_pos (mul_pos hx hy), sgnR_pos hx, sgnR_pos hy]; rfl

lemma sgnR_unit {e : Int} (he : IsUnitSign e) : sgnR (e : ℝ) = e := by
  rcases he with rfl | rfl | rfl
  · simp
  · exact sgnR_pos (by norm_num)
  · exact sgnR_neg (by norm_num)

lemma sign_eq_toSign (x : ℝ) : SignType.sign x = toSign (sgnR x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sgnR_neg hx, sign_neg hx]; rfl
  · simp [toSign]
  · rw [sgnR_pos hx, sign_pos hx]; rfl

lemma abs_eq_sgnR_mul (x : ℝ) : |x| = (sgnR x : ℝ) * x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sgnR_neg hx, abs_of_neg hx]; simp
  · simp
  · rw [sgnR_pos hx, abs_of_pos hx]; simp

/-! ### The two families -/

/-- The star at `4` (`Kind.star`) and the linear function (`Kind.lin`) with weights `w`. -/
noncomputable def famG (k : Kind) (w : Fin 4 → ℝ) (S : Finset (Fin 5)) : ℝ :=
  match k with
  | .star => if (4 : Fin 5) ∈ S then 0 else ∑ i : Fin 4, if i.castSucc ∈ S then w i else 0
  | .lin => (∑ i : Fin 4, if i.castSucc ∈ S then w i else 0) +
      if (4 : Fin 5) ∈ S then -(∑ i, w i) else 0

lemma model_unit (k : Kind) (m : Nat) : IsUnitSign (model k m).1 := by
  unfold model IsUnitSign
  cases k <;> split_ifs <;> simp

lemma model_lt (k : Kind) (m : Nat) : (model k m).2 < 16 := by
  unfold model
  cases k <;> split_ifs <;> simp <;> omega

lemma wsum_eq_sum (w : Fin 4 → ℝ) (t : Nat) :
    wsum w t = ∑ i : Fin 4, if t.testBit i then w i else 0 := by
  simp only [wsum, dot, bits, bit, Fin.sum_univ_four]
  split_ifs <;> simp_all

private lemma testBit_mod16 (m : Nat) (i : Fin 4) : (m % 16).testBit i = m.testBit i := by
  have : (16 : Nat) = 2 ^ 4 := rfl
  rw [this, Nat.testBit_mod_two_pow]
  simp [i.isLt]

private lemma bits_compl : ∀ x < 16, bits x + bits (15 - x) = bits 15 := by
  decide

private lemma bits_15 : bits 15 = ⟨1, 1, 1, 1⟩ := by decide

lemma famG_eq (k : Kind) (w : Fin 4 → ℝ) (S : Finset (Fin 5)) (m : Nat)
    (hS : ∀ x : Fin 5, x ∈ S ↔ m.testBit x) :
    famG k w S = ((model k m).1 : ℝ) * wsum w (model k m).2 := by
  have hbase : (∑ i : Fin 4, if i.castSucc ∈ S then w i else 0) = wsum w (m % 16) := by
    rw [wsum_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [testBit_mod16]
    have hi := hS i.castSucc
    simp only [Fin.val_castSucc] at hi
    by_cases h : m.testBit i <;> simp [hi, h]
  have h4 : ((4 : Fin 5) ∈ S) ↔ m.testBit 4 := hS 4
  unfold famG model
  cases k
  · by_cases hm : m.testBit 4
    · simp [h4.mpr hm, hm]
    · simp only [h4, hm, ite_false, Bool.false_eq_true, hbase]
      split_ifs with h0 <;> simp [h0]
  · by_cases hm : m.testBit 4
    · have hall : (∑ i : Fin 4, w i) = wsum w 15 := by
        simp [wsum, bits_15, dot, Fin.sum_univ_four]
      have hc : wsum w (m % 16) + -wsum w 15 = -wsum w (15 - m % 16) := by
        have := congrArg (fun v => V4.dot v w) (bits_compl (m % 16) (Nat.mod_lt _ (by norm_num)))
        simp only [dot_add] at this
        simp only [wsum]; linarith
      simp only [h4.mpr hm, hm, ite_true, hbase, hall, hc]
      split_ifs with h0
      · rw [h0]; simp
      · push_cast; ring
    · simp only [h4, hm, ite_false, Bool.false_eq_true, hbase, add_zero]
      split_ifs with h0 <;> simp [h0]

/-! ### Signs of the subset sums -/

/-- `w` has the signs `sig` on the masks `1, …, sig.length`. -/
def Match (sig : List Int) (w : Fin 4 → ℝ) : Prop :=
  ∀ j < sig.length, sig.getD j 0 = sgnR (wsum w (j + 1))

lemma sgnAt_eq {sig : List Int} {w : Fin 4 → ℝ} (h : Match sig w) (hl : sig.length = 15)
    {t : Nat} (ht : t < 16) : sgnAt sig t = sgnR (wsum w t) := by
  unfold sgnAt
  split_ifs with h0
  · subst h0; simp [sgnR]
  · have := h (t - 1) (by omega)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)] at this

/-! ### The content as a sum over masks -/

/-- The content of a set function on `Fin 5`. -/
noncomputable def cont5 (G : Finset (Fin 5) → ℝ) : ℝ :=
  ∑ S : Finset (Fin 5), (-1 : ℝ) ^ (5 - S.card) * relu (G S)

/-- The set with mask `m`. -/
def maskSet (m : Nat) : Finset (Fin 5) := univ.filter fun x => m.testBit x

lemma mem_maskSet (m : Nat) (x : Fin 5) : x ∈ maskSet m ↔ m.testBit x := by
  simp [maskSet]

lemma maskSet_injOn : Set.InjOn maskSet (Finset.range 32 : Set Nat) := by
  intro m hm m' hm' h
  simp only [coe_range, Set.mem_Iio] at hm hm'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · have := congrArg (fun S => (⟨i, hi⟩ : Fin 5) ∈ S) h
    simpa [mem_maskSet] using this
  · have hle : 32 ≤ 2 ^ i :=
      le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm' hle)]

lemma sum_finset_fin5 (F : Finset (Fin 5) → ℝ) :
    ∑ S : Finset (Fin 5), F S = ∑ m ∈ Finset.range 32, F (maskSet m) := by
  have himg : (Finset.range 32).image maskSet = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn maskSet_injOn]
    simp
  rw [← Finset.sum_image (f := F) maskSet_injOn, himg]

lemma list_sum_range (n : Nat) (f : Nat → ℝ) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma parity_eq : ∀ m < 32, (-1 : Int) ^ (5 - (maskSet m).card) = parity m := by
  decide

/-! ### The left side -/

lemma lhsTerm_dot (k : Kind) (sig : List Int) (w : Fin 4 → ℝ) (h : Match sig w)
    (hl : sig.length = 15) {m : Nat} (hm : m < 32) :
    (lhsTerm k sig m).dot w =
      24 * ((-1 : ℝ) ^ (5 - (maskSet m).card) * relu (famG k w (maskSet m))) := by
  rw [famG_eq k w _ m (mem_maskSet m), relu_unit (model_unit k m),
    sgnAt_eq h hl (model_lt k m) |>.symm]
  have hp : ((-1 : ℝ) ^ (5 - (maskSet m).card)) = (parity m : ℝ) := by
    have := congrArg (fun z : Int => (z : ℝ)) (parity_eq m hm)
    simpa using this
  rw [hp]
  simp only [lhsTerm]
  split_ifs with hpos
  · rw [dot_smul]; simp only [wsum]; push_cast; ring
  · simp

theorem lhs24_dot (k : Kind) (sig : List Int) (w : Fin 4 → ℝ) (h : Match sig w)
    (hl : sig.length = 15) : (lhs24 k sig).dot w = 24 * cont5 (famG k w) := by
  rw [lhs24, dot_sum, cont5, sum_finset_fin5, Finset.mul_sum, ← list_sum_range]
  congr 1
  apply List.map_congr_left
  intro m hm
  exact lhsTerm_dot k sig w h hl (List.mem_range.mp hm)

/-! ### The right side -/

/-- The certificate summed over the orderings of `Fin 5`. -/
noncomputable def chain5 (G : Finset (Fin 5) → ℝ) : ℝ :=
  (perms5.map fun l => Ycert fun i : Fin 4 => G (l.take (i.val + 1)).toFinset).sum

/-- The masks of the prefix sets of `l`. -/
def prefixMasks (l : List (Fin 5)) : List Nat :=
  (List.range 4).map fun i => ((l.take (i + 1)).map fun x => 2 ^ x.val).sum

lemma chainMasks_eq : chainMasks = perms5.map prefixMasks := rfl

set_option maxRecDepth 100000 in
lemma mem_prefix : ∀ l ∈ perms5, ∀ i : Fin 4, ∀ x : Fin 5,
    x ∈ l.take (i.val + 1) ↔
      (((l.take (i.val + 1)).map fun y : Fin 5 => 2 ^ y.val).sum).testBit x := by
  decide +kernel

lemma Ycert_sym (e : Fin 4 → Int) (he : ∀ i, IsUnitSign (e i)) (x : Fin 4 → ℝ) :
    24 * Ycert (fun i => (e i : ℝ) * x i) =
      if e 0 * sgnR (x 0) = 0 then 0 else
        ((kappa24 (toSign (e 0 * sgnR (x 0) * e 1 * sgnR (x 1)))
          (toSign (e 0 * sgnR (x 0) * e 2 * sgnR (x 2)))
          (toSign (e 0 * sgnR (x 0) * e 3 * sgnR (x 3))) * sgnR (x 0) : Int) : ℝ) * x 0 := by
  have hzero : ((e 0 : ℝ) * x 0 = 0) ↔ e 0 * sgnR (x 0) = 0 := by
    rcases he 0 with h0 | h0 | h0 <;> rcases lt_trichotomy (x 0) 0 with hx | hx | hx <;>
      simp [h0, hx, sgnR_pos, sgnR_neg, ne_of_lt, ne_of_gt]
  have hsg : ∀ j, SignType.sign ((e 0 : ℝ) * x 0 * ((e j : ℝ) * x j)) =
      toSign (e 0 * sgnR (x 0) * e j * sgnR (x j)) := by
    intro j
    rw [sign_eq_toSign]
    congr 1
    rw [sgnR_mul, sgnR_mul, sgnR_mul, sgnR_unit (he 0), sgnR_unit (he j)]
    ring
  simp only [Ycert]
  by_cases hz : e 0 * sgnR (x 0) = 0
  · simp [hz, hzero.mpr hz]
  · simp only [show ¬((e 0 : ℝ) * x 0 = 0) from fun h => hz (hzero.mp h), hz, ite_false]
    rw [hsg 1, hsg 2, hsg 3]
    have habs : |(e 0 : ℝ) * x 0| = (sgnR (x 0) : ℝ) * x 0 := by
      rw [abs_mul, abs_eq_sgnR_mul (x 0)]
      rcases he 0 with h0 | h0 | h0
      · exact absurd (by simp [h0]) hz
      · simp [h0]
      · simp [h0]
    rw [habs]
    push_cast
    ring

lemma rhsTerm_dot (k : Kind) (sig : List Int) (w : Fin 4 → ℝ) (h : Match sig w)
    (hl : sig.length = 15) {l : List (Fin 5)} (hlp : l ∈ perms5) :
    (rhsTerm k sig (prefixMasks l)).dot w =
      24 * Ycert fun i : Fin 4 => famG k w (l.take (i.val + 1)).toFinset := by
  set pm : Fin 4 → Nat := fun i => ((l.take (i.val + 1)).map fun x => 2 ^ x.val).sum
  have hv : ∀ i : Fin 4, famG k w (l.take (i.val + 1)).toFinset =
      ((model k (pm i)).1 : ℝ) * wsum w (model k (pm i)).2 := fun i =>
    famG_eq k w _ _ fun x => by rw [List.mem_toFinset]; exact mem_prefix l hlp i x
  have hs : ∀ i : Fin 4, sgnAt sig (model k (pm i)).2 = sgnR (wsum w (model k (pm i)).2) :=
    fun i => sgnAt_eq h hl (model_lt k _)
  have hfun : (fun i : Fin 4 => famG k w (l.take (i.val + 1)).toFinset) =
      fun i => ((model k (pm i)).1 : ℝ) * wsum w (model k (pm i)).2 := funext hv
  rw [hfun, Ycert_sym (fun i => (model k (pm i)).1) (fun i => model_unit k _)
    (fun i => wsum w (model k (pm i)).2)]
  have hg0 : ((prefixMasks l).map (model k)).getD 0 (0, 0) = model k (pm 0) := rfl
  have hg1 : ((prefixMasks l).map (model k)).getD 1 (0, 0) = model k (pm 1) := rfl
  have hg2 : ((prefixMasks l).map (model k)).getD 2 (0, 0) = model k (pm 2) := rfl
  have hg3 : ((prefixMasks l).map (model k)).getD 3 (0, 0) = model k (pm 3) := rfl
  simp only [rhsTerm, hg0, hg1, hg2, hg3, hs 0, hs 1, hs 2, hs 3]
  split_ifs <;> simp [dot_smul, wsum]

theorem rhs24_dot (k : Kind) (sig : List Int) (w : Fin 4 → ℝ) (h : Match sig w)
    (hl : sig.length = 15) : (rhs24 k sig).dot w = 24 * chain5 (famG k w) := by
  rw [rhs24, dot_sum, chain5, chainMasks_eq, List.map_map]
  rw [show (24 : ℝ) * (perms5.map fun l => Ycert fun i : Fin 4 =>
      famG k w (l.take (i.val + 1)).toFinset).sum =
      (perms5.map fun l => 24 * Ycert fun i : Fin 4 =>
      famG k w (l.take (i.val + 1)).toFinset).sum by
    rw [← List.sum_map_mul_left]]
  congr 1
  apply List.map_congr_left
  intro l hl'
  exact rhsTerm_dot k sig w h hl hl'

/-! ### Leaves, Farkas certificates and trees -/

lemma masks_getD : ∀ j < 15, masks.getD j 0 = j + 1 := by decide

lemma sgnR_eq_zero {x : ℝ} (h : sgnR x = 0) : x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sgnR_neg hx] at h; exact absurd h (by norm_num)
  · exact hx
  · rw [sgnR_pos hx] at h; exact absurd h (by norm_num)

lemma nonneg_of_sign {s c : Int} {x : ℝ} (hs : s = sgnR x) (h : 0 ≤ s * c) : 0 ≤ (c : ℝ) * x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sgnR_neg hx] at hs; subst hs
    have : (c : ℝ) ≤ 0 := by exact_mod_cast (by omega : c ≤ 0)
    nlinarith
  · simp [hx]
  · rw [sgnR_pos hx] at hs; subst hs
    have : (0 : ℝ) ≤ c := by exact_mod_cast (by omega : 0 ≤ c)
    nlinarith

lemma pos_of_sign {s c : Int} {x : ℝ} (hs : s = sgnR x) (h : 0 ≤ s * c) (hs0 : s ≠ 0)
    (hc0 : c ≠ 0) : 0 < (c : ℝ) * x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sgnR_neg hx] at hs; subst hs
    have : (c : ℝ) < 0 := by exact_mod_cast (by omega : c < 0)
    nlinarith
  · rw [hx, sgnR_zero] at hs; exact absurd hs hs0
  · rw [sgnR_pos hx] at hs; subst hs
    have : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    nlinarith

/-- The sum `∑_j c_j w(T_j)` along aligned lists of signs, coefficients and masks. -/
lemma zip_sum_nonneg (w : Fin 4 → ℝ) :
    ∀ (s c : List Int) (ms : List Nat), s.length = c.length → c.length ≤ ms.length →
      (∀ j < s.length, s.getD j 0 = sgnR (wsum w (ms.getD j 0))) →
      (List.zip s c).all (fun p => 0 ≤ p.1 * p.2) = true →
      0 ≤ ((List.zip c ms).map fun p => (p.1 : ℝ) * wsum w p.2).sum ∧
      ((List.zip s c).any (fun p => p.1 ≠ 0 && p.2 ≠ 0) = true →
        0 < ((List.zip c ms).map fun p => (p.1 : ℝ) * wsum w p.2).sum)
  | [], _, _, h, _, _, _ => by
      rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at h; subst h; simp
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp at h
  | s :: ss, c :: cs, m :: ms, hl, hm, hsg, hall => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
        at hall
      have h0 : s = sgnR (wsum w m) := by simpa using hsg 0 (by simp)
      have ih := zip_sum_nonneg w ss cs ms (by simpa using hl) (by simpa using hm)
        (fun j hj => by simpa using hsg (j + 1) (by simpa using hj)) hall.2
      have ht := nonneg_of_sign h0 hall.1
      refine ⟨?_, ?_⟩
      · simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        linarith [ih.1]
      · intro hany
        simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
          ne_eq, decide_eq_true_eq] at hany
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        rcases hany with ⟨hs0, hc0⟩ | hany
        · linarith [pos_of_sign h0 hall.1 hs0 hc0, ih.1]
        · linarith [ih.2 hany]

lemma combo_dot (c : List Int) (w : Fin 4 → ℝ) :
    (combo c).dot w = ((List.zip c masks).map fun p => (p.1 : ℝ) * wsum w p.2).sum := by
  rw [combo, dot_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [dot_smul]; rfl

/-- `w` lies in the cone of the family. -/
def InCone (k : Kind) (w : Fin 4 → ℝ) : Prop := ∀ r ∈ cone k, 0 ≤ r.dot w

lemma coneCombo_nonneg (k : Kind) (d : List Nat) (w : Fin 4 → ℝ) (hc : InCone k w) :
    0 ≤ (coneCombo k d).dot w := by
  rw [coneCombo, dot_sum]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  rw [dot_smul]
  exact mul_nonneg (by exact_mod_cast Nat.zero_le _) (hc _ (List.of_mem_zip hp).2)

lemma match_masks {sig : List Int} {w : Fin 4 → ℝ} (h : Match sig w) (hl : sig.length ≤ 15) :
    ∀ j < sig.length, sig.getD j 0 = sgnR (wsum w (masks.getD j 0)) := fun j hj => by
  rw [masks_getD j (by omega)]; exact h j hj

theorem farkas_sound (k : Kind) (sig : List Int) (c0 d : List Nat) (w : Fin 4 → ℝ)
    (hf : farkasOk k sig c0 d = true) (h : Match sig w) (hl : sig.length ≤ 15)
    (hc : InCone k w) : False := by
  simp only [farkasOk, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨hlen, -⟩, hzero⟩, hall⟩, hany⟩ := hf
  have hz := congrArg (fun v => V4.dot v w) hzero
  simp only [dot_add, dot_zero] at hz
  rw [combo_dot] at hz
  have key := zip_sum_nonneg w sig (c0.map dec) masks hlen.symm
    (by rw [hlen]; simpa [masks] using hl) (match_masks h hl) hall
  linarith [key.2 hany, coneCombo_nonneg k d w hc]

theorem leaf_sound (k : Kind) (sig : List Int) (D : Nat) (mu0 : List Nat) (w : Fin 4 → ℝ)
    (hf : leafOk k sig D mu0 = true) (h : Match sig w) (hl : sig.length = 15) :
    cont5 (famG k w) = chain5 (famG k w) := by
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨hlen, hD⟩, hall⟩, heq⟩ := hf
  have hz := congrArg (fun v => V4.dot v w) heq
  simp only [dot_smul, dot_sub, combo_dot] at hz
  have hcombo : ((List.zip (mu0.map dec) masks).map fun p => (p.1 : ℝ) * wsum w p.2).sum = 0 := by
    have hzero : ∀ s c : List Int, ∀ ms : List Nat,
        (∀ j < s.length, s.getD j 0 = sgnR (wsum w (ms.getD j 0))) →
        s.length = c.length → c.length ≤ ms.length →
        (List.zip s c).all (fun p => p.1 = 0 || p.2 = 0) = true →
        ((List.zip c ms).map fun p => (p.1 : ℝ) * wsum w p.2).sum = 0 := by
      intro s
      induction s with
      | nil => intro c ms _ h _ _; rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at h;
                subst h; simp
      | cons x xs ih =>
        intro c ms hsg hlc hlm hal
        match c, ms with
        | [], _ => simp at hlc
        | _ :: _, [] => simp at hlm
        | y :: ys, m :: ms =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hal
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
          rw [ih ys ms (fun j hj => by simpa using hsg (j + 1) (by simpa using hj))
            (by simpa using hlc) (by simpa using hlm) hal.2, add_zero]
          rcases hal.1 with hx | hy
          · have : x = sgnR (wsum w m) := by simpa using hsg 0 (by simp)
            rw [sgnR_eq_zero (this.symm.trans hx)]; simp
          · simp [hy]
    exact hzero sig (mu0.map dec) masks (match_masks h hl.le) (by simpa [hl] using hlen.symm)
      (by simp [masks, hlen]) hall
  rw [hcombo, lhs24_dot k sig w h hl, rhs24_dot k sig w h hl] at hz
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have : (D : ℝ) * (24 * cont5 (famG k w) - 24 * chain5 (famG k w)) = 0 := by exact_mod_cast hz
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hD'.ne'
  · linarith

lemma match_append {sig : List Int} {w : Fin 4 → ℝ} (h : Match sig w) :
    Match (sig ++ [sgnR (wsum w (sig.length + 1))]) w := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [List.getD_append _ _ _ _ hj]; exact h j hj
  · simp

theorem check_sound (k : Kind) (w : Fin 4 → ℝ) (hc : InCone k w) :
    ∀ (T : STree) (sig : List Int), check k T sig = true → Match sig w → sig.length ≤ 15 →
      cont5 (famG k w) = chain5 (famG k w) := by
  intro T
  induction T with
  | leaf D mu =>
    intro sig hT h _
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hT
    exact leaf_sound k sig D mu w hT.2 h hT.1
  | bad c d =>
    intro sig hT h hl
    exact (farkas_sound k sig c d w hT h hl hc).elim
  | node p z n ihp ihz ihn =>
    intro sig hT h _
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨hlt, hp⟩, hz⟩, hn⟩ := hT
    have hm := match_append h
    have hl' : (sig ++ [sgnR (wsum w (sig.length + 1))]).length ≤ 15 := by simp; omega
    rcases lt_trichotomy (wsum w (sig.length + 1)) 0 with hx | hx | hx
    · rw [sgnR_neg hx] at hm hl'; exact ihn _ hn hm hl'
    · rw [hx, sgnR_zero] at hm hl'; exact ihz _ hz hm hl'
    · rw [sgnR_pos hx] at hm hl'; exact ihp _ hp hm hl'

/-- A successful check proves the identity on the whole cone. -/
theorem cert_of_check (k : Kind) (T : STree) (hT : check k T [] = true) (w : Fin 4 → ℝ)
    (hc : InCone k w) : cont5 (famG k w) = chain5 (famG k w) :=
  check_sound k w hc T [] hT (fun j hj => by simp at hj) (by simp)

end ReluMax.Braid.Cert

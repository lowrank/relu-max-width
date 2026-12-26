module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Folds of sums of hinges on the orthant

Let `c_k ∈ ℝ` and `v_k ∈ ℝ⁴` for `k` in a finite set `K`, and suppose that
`∑_k c_k max(⟨y, v_k⟩, 0)` is linear for `y` in the closed orthant `[0, ∞)⁴`. Then for every
mixed `u` (a vector with a positive and a negative entry), the vectors `v_k = λ_k u`, `λ_k ≠ 0`,
on the line of `u` satisfy `∑ c_k |λ_k| = 0` (`fold_line`; paper, Lemma 6.6, second part). Hence
`∑_k c_k Y(v_k) = 0` for every `Y` with `Y(t v) = |t| Y(v)` that vanishes on vectors that are not
mixed (`fold`).

The proof of `fold_line` takes a second difference along `u` at a point `y⁰` of the open orthant
with `⟨y⁰, u⟩ = 0` and `⟨y⁰, v_k⟩ ≠ 0` for every `v_k` off the line of `u`; such a point lies on a
polynomial curve in `u^⊥` and is found by avoiding the finitely many roots (`exists_generic`).
-/

open Finset

namespace ReluMax.Braid.Fold

/-- The dot product on `ℝ⁴`. -/
def dot (y v : Fin 4 → ℝ) : ℝ := ∑ i, y i * v i

/-- `v` has a positive and a negative entry. -/
def Mixed (v : Fin 4 → ℝ) : Prop := (∃ i, 0 < v i) ∧ ∃ j, v j < 0

/-- `∑_{k ∈ K} c_k max(⟨y, v_k⟩, 0)` is linear on the closed orthant. -/
def LinOnOrthant {ι : Type*} (K : Finset ι) (c : ι → ℝ) (v : ι → Fin 4 → ℝ) : Prop :=
  ∃ L : Fin 4 → ℝ, ∀ y : Fin 4 → ℝ, (∀ i, 0 ≤ y i) →
    ∑ k ∈ K, c k * max (dot y (v k)) 0 = dot y L

lemma dot_add (y z v : Fin 4 → ℝ) : dot (y + z) v = dot y v + dot z v := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_sub (y z v : Fin 4 → ℝ) : dot (y - z) v = dot y v - dot z v := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_smul (t : ℝ) (y v : Fin 4 → ℝ) : dot (t • y) v = t * dot y v := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_smul_right (t : ℝ) (y v : Fin 4 → ℝ) : dot y (t • v) = t * dot y v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_sub_right (y v w : Fin 4 → ℝ) : dot y (v - w) = dot y v - dot y w := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_comm (y v : Fin 4 → ℝ) : dot y v = dot v y := by
  simp [dot, mul_comm]

lemma dot_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    dot (∑ j ∈ s, f j) v = ∑ j ∈ s, dot (f j) v := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma dot_single (j : Fin 4) (v : Fin 4 → ℝ) : dot (Pi.single j 1) v = v j := by
  simp [dot, Pi.single_apply]

lemma dot_self_pos {u : Fin 4 → ℝ} (hu : Mixed u) : 0 < dot u u := by
  obtain ⟨⟨i, hi⟩, -⟩ := hu
  unfold dot
  have : u i * u i ≤ ∑ j, u j * u j :=
    Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg (u j))
      (mem_univ i)
  nlinarith

/-! ### A generic point -/

/-- A point of the open orthant in `u^⊥`. -/
lemma exists_base (u : Fin 4 → ℝ) (hu : Mixed u) :
    ∃ p : Fin 4 → ℝ, (∀ i, 0 < p i) ∧ dot p u = 0 := by
  set a := ∑ i, max (u i) 0
  set b := ∑ i, max (-u i) 0
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hu
  have ha : 0 < a := lt_of_lt_of_le (lt_max_of_lt_left hi)
    (Finset.single_le_sum (f := fun i => max (u i) 0) (fun _ _ => le_max_right _ _) (mem_univ i))
  have hb : 0 < b := lt_of_lt_of_le (lt_max_of_lt_left (neg_pos.mpr hj))
    (Finset.single_le_sum (f := fun i => max (-u i) 0) (fun _ _ => le_max_right _ _)
      (mem_univ j))
  refine ⟨fun i => if 0 < u i then b else if u i < 0 then a else 1, fun i => ?_, ?_⟩
  · dsimp only; split_ifs <;> linarith
  · have hterm : ∀ i, (if 0 < u i then b else if u i < 0 then a else 1) * u i =
        b * max (u i) 0 - a * max (-u i) 0 := by
      intro i
      rcases lt_trichotomy (u i) 0 with h | h | h
      · simp [h, not_lt.mpr h.le, max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]
      · simp [h]
      · simp [h, max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le)]
    unfold dot
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

/-- The zero set of a nonzero polynomial function of degree at most `4` is finite. -/
lemma finite_zeros (a : Fin 5 → ℝ) (ha : ∃ j, a j ≠ 0) :
    {s : ℝ | ∑ j : Fin 5, a j * s ^ (j : ℕ) = 0}.Finite := by
  set P : Polynomial ℝ := ∑ j : Fin 5, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
  have heval : ∀ s, P.eval s = ∑ j : Fin 5, a j * s ^ (j : ℕ) := by
    intro s; simp [P, Polynomial.eval_finsetSum]
  have hcoeff : ∀ j : Fin 5, P.coeff j = a j := by
    intro j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [ite_eq_right_iff]; exact fun h => absurd (Fin.ext h.symm) hb
    · simp
  have hP : P ≠ 0 := by
    obtain ⟨j, hj⟩ := ha
    intro h
    apply hj
    rw [← hcoeff j, h, Polynomial.coeff_zero]
  by_contra hinf
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  simpa [Polynomial.IsRoot, heval] using hinf

/-- A point of the open orthant in `u^⊥` off finitely many hyperplanes `v^⊥`, `v ∉ ℝ u`. -/
lemma exists_generic (u : Fin 4 → ℝ) (hu : Mixed u) (W : Finset (Fin 4 → ℝ))
    (hW : ∀ v ∈ W, ∀ t : ℝ, v ≠ t • u) :
    ∃ y : Fin 4 → ℝ, (∀ i, 0 < y i) ∧ dot y u = 0 ∧ ∀ v ∈ W, dot y v ≠ 0 := by
  obtain ⟨p, hp, hpu⟩ := exists_base u hu
  set n2 := dot u u
  have hn2 : 0 < n2 := dot_self_pos hu
  set z : Fin 4 → Fin 4 → ℝ := fun j => Pi.single j 1 - (u j / n2) • u
  have hzu : ∀ j, dot (z j) u = 0 := by
    intro j
    simp only [z, dot_sub, dot_smul, dot_single]
    field_simp
    ring
  have hzv : ∀ j v, dot (z j) v = v j - u j / n2 * dot u v := by
    intro j v; simp only [z, dot_sub, dot_smul, dot_single]
  set γ : ℝ → Fin 4 → ℝ := fun s => p + ∑ j : Fin 4, s ^ ((j : ℕ) + 1) • z j
  have hγu : ∀ s, dot (γ s) u = 0 := by
    intro s
    simp [γ, dot_add, dot_sum, dot_smul, hzu, hpu]
  -- coefficients of `s ↦ ⟨γ s, v⟩`
  set coef : (Fin 4 → ℝ) → Fin 5 → ℝ := fun v => Fin.cons (dot p v) fun j => dot (z j) v
  have hγv : ∀ v s, dot (γ s) v = ∑ j : Fin 5, coef v j * s ^ (j : ℕ) := by
    intro v s
    rw [Fin.sum_univ_succ]
    simp [γ, coef, dot_add, dot_sum, dot_smul, mul_comm]
  have hfin : ∀ v ∈ W, {s : ℝ | dot (γ s) v = 0}.Finite := by
    intro v hv
    simp only [hγv]
    apply finite_zeros
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hW v hv (dot u v / n2)
    funext j
    have := hall j.succ
    simp only [coef, Fin.cons_succ, hzv] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp at this ⊢
    linarith
  have hbad : (⋃ v ∈ W, {s : ℝ | dot (γ s) v = 0}).Finite :=
    Set.Finite.biUnion W.finite_toSet fun v hv => hfin v hv
  -- coordinates stay positive for small `s`
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image univ p ⟨0, mem_univ _⟩
  set m := p i₀
  have hm : 0 < m := hp i₀
  set M := ∑ j : Fin 4, ∑ i : Fin 4, |z j i| + 1
  have hM0 : 0 ≤ ∑ j : Fin 4, ∑ i : Fin 4, |z j i| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 < M := by show 0 < ∑ j : Fin 4, ∑ i : Fin 4, |z j i| + 1; linarith
  set δ := min 1 (m / (2 * M))
  have hδ : 0 < δ := lt_min one_pos (div_pos hm (by linarith))
  obtain ⟨s, hs, hsbad⟩ := ((Set.Ioo_infinite hδ).sdiff hbad).nonempty
  refine ⟨γ s, fun i => ?_, hγu s, fun v hv h => hsbad ?_⟩
  · have hs1 : s ≤ 1 := hs.2.le.trans (min_le_left _ _)
    have hs0 : 0 < s := hs.1
    have hsM : s * M < m := by
      have : s < m / (2 * M) := hs.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at this
      nlinarith
    have hbound : |∑ j : Fin 4, s ^ ((j : ℕ) + 1) * z j i| ≤ s * M := by
      calc |∑ j : Fin 4, s ^ ((j : ℕ) + 1) * z j i|
          ≤ ∑ j : Fin 4, |s ^ ((j : ℕ) + 1) * z j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 4, s * ∑ i : Fin 4, |z j i| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_pos (pow_pos hs0 _)]
            have hpow : s ^ ((j : ℕ) + 1) ≤ s := by
              calc s ^ ((j : ℕ) + 1) = s * s ^ (j : ℕ) := by ring
                _ ≤ s * 1 := by
                  gcongr; exact pow_le_one₀ hs0.le hs1
                _ = s := mul_one s
            have hzi : |z j i| ≤ ∑ i : Fin 4, |z j i| :=
              Finset.single_le_sum (f := fun i => |z j i|) (fun _ _ => abs_nonneg _) (mem_univ i)
            calc s ^ ((j : ℕ) + 1) * |z j i| ≤ s * |z j i| :=
                  mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
              _ ≤ s * ∑ i : Fin 4, |z j i| := mul_le_mul_of_nonneg_left hzi hs0.le
        _ = s * (M - 1) := by rw [← Finset.mul_sum]; simp only [M]; ring
        _ ≤ s * M := by nlinarith
    have hγi : γ s i = p i + ∑ j : Fin 4, s ^ ((j : ℕ) + 1) * z j i := by
      simp [γ, Finset.sum_apply]
    rw [hγi]
    have := neg_abs_le (∑ j : Fin 4, s ^ ((j : ℕ) + 1) * z j i)
    linarith [hi₀ i (mem_univ i)]
  · exact Set.mem_biUnion hv h

/-! ### The fold lemma -/

lemma max_smul_eq (t s : ℝ) : max (t * s) 0 = |t| * max s 0 + min t 0 * s := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, min_eq_right ht, zero_mul, add_zero]
    rcases le_or_gt 0 s with hs | hs
    · rw [max_eq_left (mul_nonneg ht hs), max_eq_left hs]
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht hs.le), max_eq_right hs.le, mul_zero]
  · rw [abs_of_neg ht, min_eq_left ht.le]
    rcases le_or_gt 0 s with hs | hs
    · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg ht.le hs), max_eq_left hs]; ring
    · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos ht.le hs.le), max_eq_right hs.le]; ring

lemma second_diff_off {a b t : ℝ} (ha : a ≠ 0) (ht : |t * b| < |a|) :
    max (a + t * b) 0 + max (a - t * b) 0 - 2 * max a 0 = 0 := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · rw [abs_of_neg ha] at ht
    have h1 := le_abs_self (t * b); have h2 := neg_abs_le (t * b)
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right ha.le]; ring
  · rw [abs_of_pos ha] at ht
    have h1 := le_abs_self (t * b); have h2 := neg_abs_le (t * b)
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left ha.le]; ring

lemma second_diff_on (r : ℝ) : max r 0 + max (-r) 0 - 2 * max 0 0 = |r| := by
  rcases le_or_gt 0 r with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; simp
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), abs_of_neg h]; simp

/-- **The fold on a line** (paper, Lemma 6.6, second part). -/
theorem fold_line {ι : Type*} [DecidableEq ι] (K : Finset ι) (c : ι → ℝ) (v : ι → Fin 4 → ℝ)
    (hK : LinOnOrthant K c v) (u : Fin 4 → ℝ) (hu : Mixed u) (lam : ι → ℝ) (Ku : Finset ι)
    (hKu : Ku ⊆ K) (hv : ∀ k ∈ Ku, v k = lam k • u)
    (hrest : ∀ k ∈ K \ Ku, v k = 0 ∨ ∀ t : ℝ, v k ≠ t • u) :
    ∑ k ∈ Ku, c k * |lam k| = 0 := by
  classical
  obtain ⟨L, hL⟩ := hK
  set Kn := (K \ Ku).filter fun k => v k ≠ 0
  obtain ⟨y0, hy0, hy0u, hy0v⟩ := exists_generic u hu (Kn.image v) (by
    intro w hw t
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
    obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
    rcases hrest k hk1 with h | h
    · exact absurd h hk2
    · exact h t)
  -- a small step `t`
  set T : Finset ℝ := (univ.image fun i => y0 i / (|u i| + 1)) ∪
    (Kn.image fun k => |dot y0 (v k)| / (|dot u (v k)| + 1))
  have hTne : T.Nonempty := ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_univ (0 : Fin 4)))⟩
  have hTpos : ∀ r ∈ T, 0 < r := by
    intro r hr
    rcases mem_union.mp hr with h | h
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h; exact div_pos (hy0 i) (by positivity)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact div_pos (abs_pos.mpr (hy0v _ (mem_image_of_mem _ hk))) (by positivity)
  set t := T.min' hTne / 2
  have ht : 0 < t := half_pos (hTpos _ (T.min'_mem hTne))
  have htT : ∀ r ∈ T, t < r := fun r hr =>
    lt_of_lt_of_le (half_lt_self (hTpos _ (T.min'_mem hTne))) (T.min'_le r hr)
  have hsmall : ∀ i, t * |u i| < y0 i := by
    intro i
    have h := htT _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg (u i), hy0 i]
  have hpos : ∀ σ : ℝ, |σ| ≤ 1 → ∀ i, 0 ≤ (y0 + (σ * t) • u) i := by
    intro σ hσ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : |σ * t * u i| ≤ t * |u i| := by
      calc |σ * t * u i| = |σ| * (t * |u i|) := by rw [abs_mul, abs_mul, abs_of_pos ht]; ring
        _ ≤ 1 * (t * |u i|) := mul_le_mul_of_nonneg_right hσ (by positivity)
        _ = t * |u i| := one_mul _
    linarith [neg_abs_le (σ * t * u i), hsmall i]
  -- the second difference of the linear side vanishes
  have hF : ∀ σ : ℝ, |σ| ≤ 1 → ∑ k ∈ K, c k * max (dot (y0 + (σ * t) • u) (v k)) 0 =
      dot y0 L + σ * t * dot u L := by
    intro σ hσ; rw [hL _ (hpos σ hσ), dot_add, dot_smul]
  have h1 := hF 1 (by simp)
  have h2 := hF (-1) (by simp)
  have h0 := hL y0 (fun i => (hy0 i).le)
  have hdiff : ∑ k ∈ K, c k * (max (dot (y0 + (1 * t) • u) (v k)) 0 +
      max (dot (y0 + (-1 * t) • u) (v k)) 0 - 2 * max (dot y0 (v k)) 0) = 0 := by
    have hsplit : ∑ k ∈ K, c k * (max (dot (y0 + (1 * t) • u) (v k)) 0 +
        max (dot (y0 + (-1 * t) • u) (v k)) 0 - 2 * max (dot y0 (v k)) 0) =
        (∑ k ∈ K, c k * max (dot (y0 + (1 * t) • u) (v k)) 0) +
        (∑ k ∈ K, c k * max (dot (y0 + (-1 * t) • u) (v k)) 0) -
        2 * ∑ k ∈ K, c k * max (dot y0 (v k)) 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, h1, h2, h0]
    ring
  -- evaluate the second difference termwise
  have hterm : ∀ k ∈ K, c k * (max (dot (y0 + (1 * t) • u) (v k)) 0 +
      max (dot (y0 + (-1 * t) • u) (v k)) 0 - 2 * max (dot y0 (v k)) 0) =
      if k ∈ Ku then c k * |lam k| * (t * dot u u) else 0 := by
    intro k hk
    by_cases hku : k ∈ Ku
    · simp only [hku, ite_true]
      rw [hv k hku]
      simp only [dot_add, dot_smul, dot_smul_right, hy0u, mul_zero, zero_add]
      have := second_diff_on (lam k * (t * dot u u))
      rw [show lam k * (1 * t * dot u u) = lam k * (t * dot u u) by ring,
        show lam k * (-1 * t * dot u u) = -(lam k * (t * dot u u)) by ring, this, abs_mul,
        abs_of_pos (mul_pos ht (dot_self_pos hu))]
      ring
    · simp only [hku, ite_false]
      by_cases hv0 : v k = 0
      · simp [hv0, dot]
      · have hkn : k ∈ Kn := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk, hku⟩, hv0⟩
        have ha := hy0v _ (mem_image_of_mem _ hkn)
        have hb := htT _ (mem_union_right _ (mem_image_of_mem (fun k =>
          |dot y0 (v k)| / (|dot u (v k)| + 1)) hkn))
        rw [lt_div_iff₀ (by positivity)] at hb
        have hlt : |t * dot u (v k)| < |dot y0 (v k)| := by
          rw [abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg (dot u (v k))]
        simp only [dot_add, dot_smul]
        rw [show dot y0 (v k) + -1 * t * dot u (v k) = dot y0 (v k) - t * dot u (v k) by ring,
          show dot y0 (v k) + 1 * t * dot u (v k) = dot y0 (v k) + t * dot u (v k) by ring,
          second_diff_off ha hlt, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hKu,
    ← Finset.sum_mul] at hdiff
  rcases mul_eq_zero.mp hdiff with h | h
  · exact h
  · exact absurd h (mul_pos ht (dot_self_pos hu)).ne'

/-- **Folds kill the certificate.** If `∑_k c_k max(⟨y, v_k⟩, 0)` is linear on the orthant and
`Y(t v) = |t| Y(v)`, `Y = 0` off mixed vectors, then `∑_k c_k Y(v_k) = 0`. -/
theorem fold {ι : Type*} [DecidableEq ι] (Y : (Fin 4 → ℝ) → ℝ)
    (hY1 : ∀ (t : ℝ) (v : Fin 4 → ℝ), Y (t • v) = |t| * Y v)
    (hY2 : ∀ v, ¬ Mixed v → Y v = 0) :
    ∀ (K : Finset ι) (c : ι → ℝ) (v : ι → Fin 4 → ℝ), LinOnOrthant K c v →
      ∑ k ∈ K, c k * Y (v k) = 0 := by
  classical
  intro K
  induction K using Finset.strongInduction with
  | H K ih =>
  intro c v hK
  by_cases hmix : ∃ k ∈ K, Mixed (v k)
  · obtain ⟨k0, hk0, hmk0⟩ := hmix
    set u := v k0
    set n2 := dot u u
    have hn2 : 0 < n2 := dot_self_pos hmk0
    set Ku := K.filter fun k => ∃ t : ℝ, t ≠ 0 ∧ v k = t • u
    set lam : ι → ℝ := fun k => dot u (v k) / n2
    have hv : ∀ k ∈ Ku, v k = lam k • u := by
      intro k hk
      obtain ⟨-, t, -, hkt⟩ := mem_filter.mp hk
      have hn2' : dot u u ≠ 0 := hn2.ne'
      rw [hkt]
      congr 1
      simp only [lam]
      rw [hkt, dot_smul_right, mul_div_assoc, div_self hn2', mul_one]
    have hrest : ∀ k ∈ K \ Ku, v k = 0 ∨ ∀ t : ℝ, v k ≠ t • u := by
      intro k hk
      obtain ⟨hkK, hkn⟩ := mem_sdiff.mp hk
      by_cases h : ∃ t : ℝ, v k = t • u
      · obtain ⟨t, ht⟩ := h
        left
        by_cases ht0 : t = 0
        · rw [ht, ht0, zero_smul]
        · exact absurd (mem_filter.mpr ⟨hkK, t, ht0, ht⟩) hkn
      · right; intro t ht; exact h ⟨t, ht⟩
    have hKu : Ku ⊆ K := filter_subset _ _
    have hA := fold_line K c v hK u hmk0 lam Ku hKu hv hrest
    have hk0u : k0 ∈ Ku := mem_filter.mpr ⟨hk0, 1, one_ne_zero, (one_smul ℝ u).symm⟩
    -- the line contributes nothing
    have hline : ∑ k ∈ Ku, c k * Y (v k) = 0 := by
      rw [Finset.sum_congr rfl fun k hk => by rw [hv k hk, hY1]]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hA, zero_mul]
    -- the rest is again linear on the orthant
    have hrestlin : LinOnOrthant (K \ Ku) c v := by
      obtain ⟨L, hL⟩ := hK
      refine ⟨L - (∑ k ∈ Ku, c k * min (lam k) 0) • u, fun y hy => ?_⟩
      have hsplit := Finset.sum_sdiff hKu (f := fun k => c k * max (dot y (v k)) 0)
      have hsum2 : ∑ k ∈ Ku, c k * max (dot y (v k)) 0 =
          (∑ k ∈ Ku, c k * |lam k|) * max (dot y u) 0 +
          (∑ k ∈ Ku, c k * min (lam k) 0) * dot y u := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hv k hk, dot_smul_right, max_smul_eq]
        ring
      rw [hA, zero_mul, zero_add] at hsum2
      rw [dot_sub_right, dot_smul_right, ← hL y hy, ← hsplit, hsum2]
      ring
    have hsub : K \ Ku ⊂ K := sdiff_ssubset hKu ⟨k0, hk0u⟩
    rw [← Finset.sum_sdiff hKu, ih _ hsub c v hrestlin, hline, add_zero]
  · exact Finset.sum_eq_zero fun k hk => by rw [hY2 _ (fun h => hmix ⟨k, hk, h⟩), mul_zero]

end ReluMax.Braid.Fold

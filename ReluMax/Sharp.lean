module

public import ReluMax.Antipodal
public import ReluMax.TheoremA

@[expose] public section

/-!
# Sharpness of the dimension bounds (paper, Example 3.1)

Let `π` swap the coordinates `2i` and `2i+1` for `2i + 1 < d`, and fix the last coordinate when
`d` is odd. On `V₀ = {x : x ∘ π = -x}` the coordinates come in pairs `±y_i` (plus a zero), so
`max_d(x) = max_d(-x)`, and `dim V₀ = ⌊d/2⌋`. On `V₀ ⊕ ℝ1`,
`max_d(x + s1) - max_d(-x - s1) = 2s`, a linear function, and the dimension is `⌊d/2⌋ + 1`.
-/

open Finset Module

namespace ReluMax

variable {d : ℕ}

/-- The pairing involution of `Fin d`. -/
def pairSwap (j : Fin d) : Fin d :=
  if j.val % 2 = 0 then (if h : j.val + 1 < d then ⟨j.val + 1, h⟩ else j)
  else ⟨j.val - 1, by omega⟩

lemma pairSwap_involutive : Function.Involutive (pairSwap (d := d)) := by
  intro j
  apply Fin.ext
  unfold pairSwap
  by_cases hj : j.val % 2 = 0
  · by_cases h : j.val + 1 < d
    · simp only [hj, ite_true, h, dite_true]
      have : (j.val + 1) % 2 ≠ 0 := by omega
      simp only [this, ite_false]
      omega
    · simp [hj, h]
  · simp only [hj, ite_false]
    have h1 : (j.val - 1) % 2 = 0 := by omega
    have h2 : j.val - 1 + 1 < d := by omega
    simp only [h1, ite_true, h2, dite_true]
    omega

/-- `pairSwap` as a permutation. -/
def pairPerm : Equiv.Perm (Fin d) := pairSwap_involutive.toPerm _

/-- `V₀ = {x : x ∘ π = -x}`. -/
def V0 (d : ℕ) : Submodule ℝ (Fin d → ℝ) where
  carrier := {x | ∀ j, x (pairSwap j) = -x j}
  add_mem' {x y} hx hy j := by simp [hx j, hy j]; ring
  zero_mem' j := by simp
  smul_mem' c x hx j := by simp [hx j]

lemma maxd_neg_of_mem_V0 [NeZero d] {x : Fin d → ℝ} (hx : x ∈ V0 d) : maxd x = maxd (-x) := by
  have : -x = fun j => x (pairPerm j) := by
    funext j; simp [pairPerm, hx j]
  rw [this, maxd_comp_perm]

lemma sum_eq_zero_of_mem_V0 {x : Fin d → ℝ} (hx : x ∈ V0 d) : ∑ j, x j = 0 := by
  have h := Equiv.sum_comp (pairPerm (d := d)) x
  simp only [pairPerm, Function.Involutive.coe_toPerm] at h
  simp only [show ∀ j, x (pairSwap j) = -x j from hx, Finset.sum_neg_distrib] at h
  linarith

/-- The embedding `y ↦ (y₀, -y₀, y₁, -y₁, …)` of `ℝ^{⌊d/2⌋}` into `V₀`. -/
def pairEmb (d : ℕ) : (Fin (d / 2) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun y j :=
    if h : j.val / 2 < d / 2 then (if j.val % 2 = 0 then y ⟨j.val / 2, h⟩ else -y ⟨j.val / 2, h⟩)
    else 0
  map_add' y z := by
    funext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c y := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma pairEmb_mem (y : Fin (d / 2) → ℝ) : pairEmb d y ∈ V0 d := by
  intro j
  simp only [pairEmb, LinearMap.coe_mk, AddHom.coe_mk]
  unfold pairSwap
  by_cases hj : j.val % 2 = 0
  · by_cases h : j.val + 1 < d
    · have e1 : (j.val + 1) / 2 = j.val / 2 := by omega
      have e2 : (j.val + 1) % 2 ≠ 0 := by omega
      have e3 : j.val / 2 < d / 2 := by omega
      simp [hj, h, e1, e2, e3]
    · have e3 : ¬ j.val / 2 < d / 2 := by omega
      simp [hj, h, e3]
  · have e1 : (j.val - 1) / 2 = j.val / 2 := by omega
    have e2 : (j.val - 1) % 2 = 0 := by omega
    have e3 : j.val / 2 < d / 2 := by omega
    simp [hj, e1, e2, e3]

lemma pairEmb_injective : Function.Injective (pairEmb d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  funext i
  have h := congrFun hy ⟨2 * i.val, by omega⟩
  have e1 : 2 * i.val / 2 = i.val := by omega
  have e2 : 2 * i.val % 2 = 0 := by omega
  simpa [pairEmb, e1, e2] using h

lemma finrank_V0 [NeZero d] : finrank ℝ (V0 d) = d / 2 := by
  have hle : d / 2 ≤ finrank ℝ (V0 d) := by
    let f : (Fin (d / 2) → ℝ) →ₗ[ℝ] V0 d := (pairEmb d).codRestrict (V0 d) pairEmb_mem
    have hf : Function.Injective f := fun y z h => pairEmb_injective (congrArg Subtype.val h)
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  have := two_mul_finrank_le (V0 d) fun x hx => maxd_neg_of_mem_V0 hx
  omega

lemma ones_not_mem_V0 [NeZero d] : (fun _ => (1 : ℝ)) ∉ V0 d := by
  intro h
  have := h 0
  norm_num at this

/-- **Sharpness of the dimension bounds.** There is a subspace of dimension `⌊d/2⌋` on which
`max_d(x) = max_d(-x)`, and one of dimension `⌊d/2⌋ + 1` on which `max_d(x) - max_d(-x)` is
linear. -/
theorem finrank_sharp [NeZero d] :
    (∃ V : Submodule ℝ (Fin d → ℝ), finrank ℝ V = d / 2 ∧ ∀ x ∈ V, maxd x = maxd (-x)) ∧
    ∃ (V : Submodule ℝ (Fin d → ℝ)) (w : Fin d → ℝ), finrank ℝ V = d / 2 + 1 ∧
      ∀ x ∈ V, maxd x - maxd (-x) = w ⬝ᵥ x := by
  refine ⟨⟨V0 d, finrank_V0, fun x hx => maxd_neg_of_mem_V0 hx⟩, ?_⟩
  set one : Fin d → ℝ := fun _ => 1 with hone
  let W := V0 d ⊔ Submodule.span ℝ {one}
  let w : Fin d → ℝ := fun _ => 2 / d
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hW : ∀ x ∈ W, maxd x - maxd (-x) = w ⬝ᵥ x := by
    intro x hx
    obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have e1 : v + s • one = v + fun _ => s := by funext j; simp [hone]
    have e2 : -(v + fun _ => s) = -v + fun _ => -s := by funext j; simp; ring
    rw [e1, e2, maxd_add_const, maxd_add_const, ← maxd_neg_of_mem_V0 hv]
    have hsum := sum_eq_zero_of_mem_V0 hv
    simp only [w, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨W, w, ?_, hW⟩
  have hle := finrank_le_of_maxd_odd W w hW
  have hone0 : one ≠ 0 := fun h => by simpa [hone] using congrFun h 0
  have hdisj : V0 d ⊓ Submodule.span ℝ {one} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx2
    by_contra hs
    have hs0 : s ≠ 0 := fun h => hs (by simp [h])
    have := (V0 d).smul_mem s⁻¹ hx1
    rw [smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
    exact ones_not_mem_V0 this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (V0 d) (Submodule.span ℝ {one})
  rw [hdisj, finrank_bot, add_zero, finrank_V0, finrank_span_singleton hone0] at hsum
  omega

end ReluMax

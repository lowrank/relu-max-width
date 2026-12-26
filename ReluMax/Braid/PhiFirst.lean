module

public import ReluMax.Braid.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# The first-vertex recursion for random orders

`phi` is defined by conditioning on the last vertex of the order. Conditioning on the first vertex
instead: the first vertex `u` has no predecessors, so it must satisfy `β u = 0`, and then every
later vertex `v` sees `u` among its predecessors, which shifts `β v` by `w u v` (`phi_first`).
-/

open Finset

namespace ReluMax.Braid

variable {α : Type*} [DecidableEq α]

lemma phi_empty (w : α → α → ℝ) (β : α → ℝ) : phi w β ∅ = 1 := by
  rw [phi_eq]; simp

open scoped Classical in
lemma phi_last (w : α → α → ℝ) (β : α → ℝ) {V : Finset α} (hV : V.Nonempty) :
    phi w β V = (∑ v ∈ V, if Balanced w β V v then phi w β (V.erase v) else 0) / V.card := by
  rw [phi_eq]
  simp only [(card_pos.mpr hV).ne', ite_false]
  rw [Finset.sum_attach V (fun v => if Balanced w β V v then phi w β (V.erase v) else 0)]

lemma balanced_shift (w : α → α → ℝ) (β : α → ℝ) {V : Finset α} {u v : α} (hu : u ∈ V)
    (huv : u ≠ v) :
    Balanced w (fun x => β x + w u x) (V.erase u) v ↔ Balanced w β V v := by
  unfold Balanced
  have hu' : u ∈ V.erase v := mem_erase.mpr ⟨huv, hu⟩
  rw [← Finset.add_sum_erase _ _ hu', erase_right_comm]
  constructor <;> intro h <;> dsimp only at h ⊢ <;> linarith

open scoped Classical in
/-- **First-vertex recursion.** -/
theorem phi_first (w : α → α → ℝ) (β : α → ℝ) : ∀ (n : ℕ) (V : Finset α), V.card = n →
    V.Nonempty → phi w β V = (∑ u ∈ V,
      if β u = 0 then phi w (fun x => β x + w u x) (V.erase u) else 0) / V.card := by
  intro n
  induction n using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  intro V hn hV
  by_cases h1 : V.card = 1
  · obtain ⟨u, rfl⟩ := card_eq_one.mp h1
    rw [phi_last w β hV]
    simp [Balanced, phi_empty]
  have h2 : 2 ≤ V.card := by have := card_pos.mpr hV; omega
  have hn1 : (1 : ℝ) < V.card := by exact_mod_cast (by omega : 1 < V.card)
  have hcast : ∀ x ∈ V, (((V.erase x).card : ℕ) : ℝ) = (V.card : ℝ) - 1 := by
    intro x hx
    rw [card_erase_of_mem hx, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : ∀ x ∈ V, (V.erase x).Nonempty := fun x hx => card_pos.mp (by
    rw [card_erase_of_mem hx]; omega)
  set f : α → α → ℝ := fun v u => if Balanced w β V v then
    (if β u = 0 then phi w (fun x => β x + w u x) ((V.erase v).erase u) else 0) else 0
  have hL : ∀ v ∈ V, (if Balanced w β V v then phi w β (V.erase v) else 0) =
      (∑ u ∈ V.erase v, f v u) / ((V.card : ℝ) - 1) := by
    intro v hv
    by_cases hb : Balanced w β V v
    · simp only [hb, ite_true]
      rw [ih _ (by rw [← hn]; exact card_erase_lt_of_mem hv) β _ rfl (hne v hv),
        hcast v hv]
      simp only [f, hb, ite_true]
    · simp [f, hb]
  have hR : ∀ u ∈ V, (if β u = 0 then phi w (fun x => β x + w u x) (V.erase u) else 0) =
      (∑ v ∈ V.erase u, f v u) / ((V.card : ℝ) - 1) := by
    intro u hu
    by_cases hβ : β u = 0
    · simp only [hβ, ite_true]
      rw [phi_last w _ (hne u hu), hcast u hu]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have huv : u ≠ v := (ne_of_mem_erase hv).symm
      simp only [f, balanced_shift w β hu huv, hβ, ite_true, erase_right_comm]
    · simp [f, hβ]
  rw [phi_last w β hV, Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, ← Finset.sum_div,
    ← Finset.sum_div]
  congr 2
  exact Finset.sum_comm' fun v u => by
    simp only [mem_erase]
    constructor
    · rintro ⟨hv, huv, hu⟩; exact ⟨⟨fun h => huv h.symm, hv⟩, hu⟩
    · rintro ⟨⟨hvu, hv⟩, hu⟩; exact ⟨hv, fun h => hvu h.symm, hu⟩

end ReluMax.Braid

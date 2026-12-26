module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Random orders of weighted graphs

A weighted graph on a finite set `V` is given by a symmetric weight `w : α → α → ℝ` (an edge
`ab` wherever `w a b ≠ 0`, `a ≠ b`), together with `β : α → ℝ`. An order of `V` is *valid* if
every vertex `v` satisfies `β v + ∑_{u before v} w u v = 0`. `phi w β V` is the probability that
a uniformly random order of `V` is valid (paper, Section 6.6), defined by conditioning on the
last vertex: it must be *balanced*, `β v + ∑_{u ∈ V \ {v}} w u v = 0`, and then the order of
`V \ {v}` must be valid.
-/

open Finset

namespace ReluMax.Braid

variable {α : Type*} [DecidableEq α]

/-- `v` is balanced in `V`: `β v + ∑_{u ∈ V \ {v}} w u v = 0`. Only a balanced vertex can come
last in a valid order of `V`. -/
def Balanced (w : α → α → ℝ) (β : α → ℝ) (V : Finset α) (v : α) : Prop :=
  β v + ∑ u ∈ V.erase v, w u v = 0

open scoped Classical in
/-- The probability that a uniformly random order of `V` is valid:
`φ(V) = (1/|V|) ∑_{v balanced} φ(V \ {v})`, `φ(∅) = 1`. -/
noncomputable def phi (w : α → α → ℝ) (β : α → ℝ) (V : Finset α) : ℝ :=
  if V.card = 0 then 1 else
    (∑ v ∈ V.attach, if Balanced w β V v then phi w β (V.erase v) else 0) / V.card
termination_by V.card
decreasing_by exact Finset.card_erase_lt_of_mem v.2

open scoped Classical in
lemma phi_eq (w : α → α → ℝ) (β : α → ℝ) (V : Finset α) :
    phi w β V = if V.card = 0 then 1 else
      (∑ v ∈ V.attach, if Balanced w β V v then phi w β (V.erase v) else 0) / V.card := by
  rw [phi]

open scoped Classical in
/-- The number of edges `{a, b} ⊆ V` (`a < b`, `w a b ≠ 0`). -/
noncomputable def edgeCount [LinearOrder α] (w : α → α → ℝ) (V : Finset α) : ℕ :=
  ((V ×ˢ V).filter fun p => p.1 < p.2 ∧ w p.1 p.2 ≠ 0).card

end ReluMax.Braid

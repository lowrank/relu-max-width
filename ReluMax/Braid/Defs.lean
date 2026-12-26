module

public import ReluMax.Local

@[expose] public section

/-!
# Braid first layers: definitions

Shared definitions for the quadratic lower bound on `w2` for networks whose first-layer
hyperplanes are braid hyperplanes `x_a - x_b = const` (paper, Section 6).

* `Quad d`: quadratic set functions `g S = ∑_{a ∈ S} α a + ∑_{a < b in S} q a b` on `Fin d`,
  stored as the pair `(α, q)`; only the values `q a b` with `a < b` matter. `Quad.w` is the
  symmetric pair weight.
* `Quad.lovOn U`: the Lovász extension of `g` restricted to the coordinates in `U`,
  `∑_{a ∈ U} α a x_a + ∑_{a < b in U} q a b min(x_a, x_b)`.
* `maxOn U`, `Identity E K c g`: the identity `max_E = lov_E h + ∑_{k ∈ K} c_k σ(lov_E g_k)`.
* `Quad.CheapOn U`: on subsets of `U`, `g` is a star or a linear function.
* `Quad.contOn U`: the top Möbius coefficient of `g₊` on `U`.
* `Ycert`, `chainSum`: the linear certificate (paper, Proposition 6.9).
* `Balanced`, `phi`: the probability that a random order of a weighted graph is valid, defined
  by conditioning on the last vertex; `edgeCount`.
* `Quad.peelWeight`, `Fr`: the survival probability `F(g)` of the paper, in closed form.
* `IsBraid`: every first-layer weight vector is a multiple of `e_a - e_b`.
-/

open Finset

namespace ReluMax.Braid

variable {d : ℕ}

/-- A quadratic set function on `Fin d`: linear coefficients `g.1` and pair coefficients `g.2`.
Only the values `g.2 a b` with `a < b` are used. -/
abbrev Quad (d : ℕ) := (Fin d → ℝ) × (Fin d → Fin d → ℝ)

namespace Quad

variable (g : Quad d)

/-- The linear coefficients. -/
def α (a : Fin d) : ℝ := g.1 a

/-- The pair coefficients, used for `a < b`. -/
def q (a b : Fin d) : ℝ := g.2 a b

/-- The symmetric pair weight: `q a b` for `a < b`, `q b a` for `b < a`, and `0` on the
diagonal. -/
def w (a b : Fin d) : ℝ := if a < b then g.q a b else if b < a then g.q b a else 0

/-- The value `g S = ∑_{a ∈ S} α a + ∑_{a < b in S} q a b`. -/
noncomputable def eval (S : Finset (Fin d)) : ℝ :=
  ∑ a ∈ S, g.α a + ∑ a ∈ S, ∑ b ∈ S with a < b, g.q a b

/-- The Lovász extension of `g` restricted to the coordinates in `U`. -/
noncomputable def lovOn (U : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  ∑ a ∈ U, g.α a * x a + ∑ a ∈ U, ∑ b ∈ U with a < b, g.q a b * min (x a) (x b)

/-- On subsets of `U`, `g` is a star at some `b ∈ U`: `g S = [b ∉ S] ∑_{c ∈ S} w c`. -/
def IsStarOn (U : Finset (Fin d)) : Prop :=
  ∃ b ∈ U, ∃ w : Fin d → ℝ, ∀ S ⊆ U, g.eval S = if b ∈ S then 0 else ∑ c ∈ S, w c

/-- On subsets of `U`, `g` is linear and vanishes on `U`: `g S = ∑_{c ∈ S} w c`. -/
def IsLinearOn (U : Finset (Fin d)) : Prop :=
  ∃ w : Fin d → ℝ, ∑ c ∈ U, w c = 0 ∧ ∀ S ⊆ U, g.eval S = ∑ c ∈ S, w c

/-- The cheap neurons on `U`: stars and linear functions. -/
def CheapOn (U : Finset (Fin d)) : Prop :=
  g.IsStarOn U ∨ g.IsLinearOn U

/-- The content: the top Möbius coefficient of `g₊ = max(g, 0)` on `U`. -/
noncomputable def contOn (U : Finset (Fin d)) : ℝ :=
  ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * relu (g.eval S)

/-- The weights of the peeling process on `E`: `-(α a + ∑_{b ∈ E \ {a}} w a b)`. If
`g E = 0`, then `g (E \ {a}) = peelWeight E a`. -/
noncomputable def peelWeight (E : Finset (Fin d)) (a : Fin d) : ℝ :=
  -(g.α a + ∑ b ∈ E.erase a, g.w a b)

end Quad

/-- `max_{i ∈ U} z i`, and `0` for empty `U`. -/
noncomputable def maxOn (U : Finset (Fin d)) (z : Fin d → ℝ) : ℝ :=
  if h : U.Nonempty then U.sup' h z else 0

/-- The identity `max_E = lov_E h + ∑_{k ∈ K} c_k σ(lov_E g_k)` on `ℝ^d`, for some `h`. -/
def Identity {ι : Type*} (E : Finset (Fin d)) (K : Finset ι) (c : ι → ℝ) (g : ι → Quad d) :
    Prop :=
  ∃ h : Quad d, ∀ x, maxOn E x = h.lovOn E x + ∑ k ∈ K, c k * relu ((g k).lovOn E x)

/-- A first layer is braid if every weight vector is a multiple of `e_a - e_b` with `a ≠ b`. -/
def IsBraid {w1 : ℕ} (A : Matrix (Fin w1) (Fin d) ℝ) : Prop :=
  ∀ j, ∃ a b : Fin d, a ≠ b ∧ ∃ t : ℝ, A j = t • (Pi.single a 1 - Pi.single b 1)

/-! ### The certificate -/

/-- `24 κ(+, s₁, s₂, s₃)`: the certificate weights on sign vectors whose first entry is `+`
(paper, Table 1; `code/verify_L.py`, `K24`). Non-mixed patterns get `0`. -/
def kappa24 : SignType → SignType → SignType → ℤ
  | .pos, .pos, .neg => 4
  | .pos, .neg, .pos => -9
  | .pos, .neg, .neg => -5
  | .pos, .neg, .zero => -3
  | .pos, .zero, .neg => -4
  | .neg, .pos, .pos => 6
  | .neg, .pos, .neg => 10
  | .neg, .pos, .zero => 6
  | .neg, .neg, .pos => -3
  | .neg, .neg, .neg => 1
  | .neg, .neg, .zero => 3
  | .neg, .zero, .pos => 4
  | .neg, .zero, .neg => 0
  | .neg, .zero, .zero => 0
  | .zero, .pos, .neg => 7
  | .zero, .neg, .pos => -6
  | .zero, .neg, .neg => 1
  | .zero, .neg, .zero => 3
  | .zero, .zero, .neg => 0
  | _, _, _ => 0

/-- The certificate `Y(v) = κ(sgn v) |v₀|`, with `κ = 0` when `v₀ = 0`; the signs are
normalised by the sign of `v₀`. -/
noncomputable def Ycert (v : Fin 4 → ℝ) : ℝ :=
  if v 0 = 0 then 0 else
    |v 0| * ((kappa24 (SignType.sign (v 0 * v 1)) (SignType.sign (v 0 * v 2))
      (SignType.sign (v 0 * v 3)) : ℤ) : ℝ) / 24

/-- The `120` orderings of `Fin 5`, as lists, in lexicographic order. -/
def perms5 : List (List (Fin 5)) := [
  [0,1,2,3,4], [0,1,2,4,3], [0,1,3,2,4], [0,1,3,4,2], [0,1,4,2,3], [0,1,4,3,2],
  [0,2,1,3,4], [0,2,1,4,3], [0,2,3,1,4], [0,2,3,4,1], [0,2,4,1,3], [0,2,4,3,1],
  [0,3,1,2,4], [0,3,1,4,2], [0,3,2,1,4], [0,3,2,4,1], [0,3,4,1,2], [0,3,4,2,1],
  [0,4,1,2,3], [0,4,1,3,2], [0,4,2,1,3], [0,4,2,3,1], [0,4,3,1,2], [0,4,3,2,1],
  [1,0,2,3,4], [1,0,2,4,3], [1,0,3,2,4], [1,0,3,4,2], [1,0,4,2,3], [1,0,4,3,2],
  [1,2,0,3,4], [1,2,0,4,3], [1,2,3,0,4], [1,2,3,4,0], [1,2,4,0,3], [1,2,4,3,0],
  [1,3,0,2,4], [1,3,0,4,2], [1,3,2,0,4], [1,3,2,4,0], [1,3,4,0,2], [1,3,4,2,0],
  [1,4,0,2,3], [1,4,0,3,2], [1,4,2,0,3], [1,4,2,3,0], [1,4,3,0,2], [1,4,3,2,0],
  [2,0,1,3,4], [2,0,1,4,3], [2,0,3,1,4], [2,0,3,4,1], [2,0,4,1,3], [2,0,4,3,1],
  [2,1,0,3,4], [2,1,0,4,3], [2,1,3,0,4], [2,1,3,4,0], [2,1,4,0,3], [2,1,4,3,0],
  [2,3,0,1,4], [2,3,0,4,1], [2,3,1,0,4], [2,3,1,4,0], [2,3,4,0,1], [2,3,4,1,0],
  [2,4,0,1,3], [2,4,0,3,1], [2,4,1,0,3], [2,4,1,3,0], [2,4,3,0,1], [2,4,3,1,0],
  [3,0,1,2,4], [3,0,1,4,2], [3,0,2,1,4], [3,0,2,4,1], [3,0,4,1,2], [3,0,4,2,1],
  [3,1,0,2,4], [3,1,0,4,2], [3,1,2,0,4], [3,1,2,4,0], [3,1,4,0,2], [3,1,4,2,0],
  [3,2,0,1,4], [3,2,0,4,1], [3,2,1,0,4], [3,2,1,4,0], [3,2,4,0,1], [3,2,4,1,0],
  [3,4,0,1,2], [3,4,0,2,1], [3,4,1,0,2], [3,4,1,2,0], [3,4,2,0,1], [3,4,2,1,0],
  [4,0,1,2,3], [4,0,1,3,2], [4,0,2,1,3], [4,0,2,3,1], [4,0,3,1,2], [4,0,3,2,1],
  [4,1,0,2,3], [4,1,0,3,2], [4,1,2,0,3], [4,1,2,3,0], [4,1,3,0,2], [4,1,3,2,0],
  [4,2,0,1,3], [4,2,0,3,1], [4,2,1,0,3], [4,2,1,3,0], [4,2,3,0,1], [4,2,3,1,0],
  [4,3,0,1,2], [4,3,0,2,1], [4,3,1,0,2], [4,3,1,2,0], [4,3,2,0,1], [4,3,2,1,0]]

/-- The set of the first `i` elements of the ordering `l` of `Fin 5`, carried to `U` by the
increasing enumeration of `U`. -/
noncomputable def chainSet (U : Finset (Fin d)) (hU : U.card = 5) (l : List (Fin 5)) (i : ℕ) :
    Finset (Fin d) :=
  ((l.take i).toFinset).map (U.orderEmbOfFin hU).toEmbedding

/-- The chain vector `(g S₁, g S₂, g S₃, g S₄)` of `g` along the ordering `l` of `U`. -/
noncomputable def chainVec (g : Quad d) (U : Finset (Fin d)) (hU : U.card = 5)
    (l : List (Fin 5)) : Fin 4 → ℝ :=
  fun i => g.eval (chainSet U hU l (i.val + 1))

/-- The certificate summed over the `120` orderings of `U`. -/
noncomputable def chainSum (g : Quad d) (U : Finset (Fin d)) (hU : U.card = 5) : ℝ :=
  (perms5.map fun l => Ycert (chainVec g U hU l)).sum

/-! ### Random orders of weighted graphs -/

section orders

variable {α : Type*} [DecidableEq α]

/-- `v` is balanced in `V`: `β v + ∑_{u ∈ V \ {v}} w u v = 0`. Only a balanced vertex can come
last in a valid order of `V`. -/
def Balanced (w : α → α → ℝ) (β : α → ℝ) (V : Finset α) (v : α) : Prop :=
  β v + ∑ u ∈ V.erase v, w u v = 0

open scoped Classical in
/-- The probability that a uniformly random order of `V` is valid, i.e. that every vertex `v`
satisfies `β v + ∑_{u before v} w u v = 0`. Defined by conditioning on the last vertex, which
must be balanced: `φ(V) = (1/|V|) ∑_{v balanced} φ(V \ {v})`, `φ(∅) = 1`. -/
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

end orders

/-! ### The survival probability -/

open scoped Classical in
/-- The survival probability `F(g)` on `E`: for a uniformly random order of `E`, the
probability that `g` vanishes on every prefix set of size `≥ 5` (given `g E = 0`) and that `g`
is not cheap on the first five elements. Closed form: the first five elements form a uniform
`5`-set `U`, and given `U` the removal order of `E \ U` is uniform. -/
noncomputable def Fr (g : Quad d) (E : Finset (Fin d)) : ℝ :=
  (∑ U ∈ E.powersetCard 5, if g.CheapOn U then 0 else phi g.w (g.peelWeight E) (E \ U)) /
    (E.card.choose 5)

end ReluMax.Braid

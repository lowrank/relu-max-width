module

public import ReluMax.Braid.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Random orders of weighted graphs: the bound `φ ≤ 3 / (3 + e)`

This file proves `phi_le_edgeCount` (paper, Theorem 6.17 "random orders", second inequality):
if `w` is symmetric and `β` vanishes off a single vertex `y`, then the probability `phi w β V`
that a uniformly random order of `V` is valid is at most `3 / (3 + e(V))`.

All graph notions refer to the graph induced on the current vertex set `V` (edges: `w a b ≠ 0`):
`nbr w V x` is the neighbourhood, `deg w V x` the degree, `excess w β V x` the excess `δ_x`
(`x` is balanced iff `δ_x = 0`).

## The argument

We prove the stronger `phi w β V ≤ 3 / (3 + X(V))` (`phi_le_psi`) for the potential
`X = e + u + ℓ` (`potX`; `u` = number of unbalanced vertices, `ℓ` = number of unbalanced
vertices of degree `1`), written as `X(V) = e(V) + ∑_x χ_V(x)` with `χ_V(x) ∈ {0, 1, 2}`
(`chi`). Unlike the paper we use the *global* potential `ψ(V) = 3 / (3 + X(V))` rather than the
product over connected components; no connected components are needed anywhere.

* **Induction** (`phi_le_psi`): `φ(V) = (1/k) ∑_{v balanced} φ(V - v)`, so it suffices to show
  (LI) `∑_{v ∈ B} ψ(V - v) ≤ k ψ(V)` (`sum_psi_le`), which is equivalent to
  `R := ∑_{v ∈ B} (X - X_v) / (3 + X_v) ≤ u`, `X_v = X(V - v)` (`sum_balanced_le`).
* **Bookkeeping** (`potX_sub`): for balanced `v`,
  `X - X_v = ∑_{z ∈ N(v)} c_{vz}` with `c_{vz} = 1 + χ_V(z) - χ_{V-v}(z)` (`gain`). For a
  balanced neighbour `z`, `c_{vz} = -[deg z = 2]` (`gain_balanced`).
* **Charging** (`potX_sub_le`, `sum_lam_le`): the balanced degree-2 neighbours of `v` dominate
  `∑_{c ∈ N(v) ∩ U} λ^c_v`, where `λ^c_v` (`lam`) counts balanced `x` with `N(x) = {c, v}`.
  Exchanging the order of summation gives `R ≤ ∑_{c ∈ U} D_c` with
  `D_c = ∑_{v ∈ N(c) ∩ B} (c_{vc} - λ^c_v) / (3 + X_v)`.
* **`D_c ≤ 1`** (`sum_charge_le_one`). If `deg c ≤ 1` there is at most one term and it is
  at most `3 / 3`. If `r = deg c ≥ 2` then `c_{vc} ≤ 2`. Let `a = |N(c) ∩ U|` and
  `F = {v ∈ N(c) ∩ B : λ^c_v ≥ 1}`; the numerators are at most `2`, and at most `1` on `F`, so
  their positive parts sum to at most `2(r - a) - |F|`, while (`key_bound`)
  `3 + X_v ≥ 2r - a - |F|` for every `v ∈ N(c)`. Hence `D_c ≤ (2(r-a) - |F|)/(2r - a - |F|) ≤ 1`.

## Deviations from the paper

* Global potential instead of the product over components (see above); isolated vertices need
  no special treatment.
* The cases `d_w = 2` and `d_w ≥ 3` of the paper are handled together (`r ≥ 2`); in particular
  the observation that fixers of a degree-2 vertex force `w = y` is not needed.
* The number `ν` of `w`-fans is replaced by `|F|` (each fan contributes an element of `F`, so
  `|F| ≥ ν` and our bound on `3 + X_v` is implied by the paper's), and the tree-component count
  in step (a) is replaced by the **forest bound** `card_le_edgeCount_add_leafParents`: if every
  vertex of `S ⊆ H` has a neighbour in `H`, then `|S| ≤ e(H) + |P|`, where `P` is the set of
  vertices of `S` that are the only `H`-neighbour of some vertex of `S`. It is proved by
  induction on `|H|` (delete a vertex outside `S` or in `P`; otherwise `S = H` has minimum
  degree `≥ 2` and the handshake lemma applies). In `key_bound` it is applied to
  `H = V - v - c` and `S` = the neighbours of `c` that are balanced in `V - v`, not adjacent to
  `v`, and of degree `≥ 2` in `V - v`; then `P ⊆ F`.
-/

open Finset

namespace ReluMax.Braid

open scoped Classical

section Psi

variable {α : Type*} [DecidableEq α]

/-! ### Neighbourhoods and degrees -/

section Nbr

/-- The neighbours of `x` inside `V`: the `u ∈ V \ {x}` with `w u x ≠ 0`. -/
noncomputable def nbr (w : α → α → ℝ) (V : Finset α) (x : α) : Finset α :=
  (V.erase x).filter fun u => w u x ≠ 0

/-- The degree of `x` in the graph induced on `V`. -/
noncomputable def deg (w : α → α → ℝ) (V : Finset α) (x : α) : ℕ := (nbr w V x).card

variable (w : α → α → ℝ)

lemma mem_nbr {V : Finset α} {x u : α} : u ∈ nbr w V x ↔ u ∈ V ∧ u ≠ x ∧ w u x ≠ 0 := by
  unfold nbr
  simp only [mem_filter, mem_erase]
  tauto

lemma nbr_subset (V : Finset α) (x : α) : nbr w V x ⊆ V.erase x := filter_subset _ _

lemma nbr_symm (hw : ∀ a b, w a b = w b a) {V : Finset α} {x u : α} (hx : x ∈ V)
    (h : u ∈ nbr w V x) : x ∈ nbr w V u := by
  rw [mem_nbr] at h ⊢
  exact ⟨hx, h.2.1.symm, by rw [hw]; exact h.2.2⟩

lemma nbr_erase (V : Finset α) (v x : α) : nbr w (V.erase v) x = (nbr w V x).erase v := by
  ext u
  simp only [mem_nbr, mem_erase]
  tauto

lemma deg_erase_of_mem {V : Finset α} {v x : α} (h : v ∈ nbr w V x) :
    deg w (V.erase v) x + 1 = deg w V x := by
  unfold deg
  rw [nbr_erase, card_erase_add_one h]

lemma deg_erase_of_notMem {V : Finset α} {v x : α} (h : v ∉ nbr w V x) :
    deg w (V.erase v) x = deg w V x := by
  unfold deg
  rw [nbr_erase, erase_eq_of_notMem h]

lemma deg_erase (V : Finset α) (v x : α) :
    deg w V x = deg w (V.erase v) x + if v ∈ nbr w V x then 1 else 0 := by
  split_ifs with h
  · exact (deg_erase_of_mem w h).symm
  · rw [deg_erase_of_notMem w h, add_zero]

lemma sum_erase_eq_sum_nbr (V : Finset α) (x : α) :
    ∑ u ∈ V.erase x, w u x = ∑ u ∈ nbr w V x, w u x :=
  (sum_filter_ne_zero _).symm

end Nbr

/-! ### Edge counts -/

section Edges

variable [LinearOrder α] (w : α → α → ℝ)

/-- Handshake lemma: twice the number of edges is the sum of the degrees. -/
lemma two_mul_edgeCount (hw : ∀ a b, w a b = w b a) (V : Finset α) :
    2 * edgeCount w V = ∑ x ∈ V, deg w V x := by
  set A := (V ×ˢ V).filter fun p => p.1 < p.2 ∧ w p.1 p.2 ≠ 0
  set A' := (V ×ˢ V).filter fun p => p.2 < p.1 ∧ w p.1 p.2 ≠ 0
  set D := (V ×ˢ V).filter fun p => p.1 ≠ p.2 ∧ w p.1 p.2 ≠ 0
  have hA : edgeCount w V = A.card := by
    unfold edgeCount
    congr 1
  have hAA' : A.card = A'.card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [A, A', mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [hw]; exact hp.2.2⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [A, A', mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, by rw [hw]; exact hq.2.2⟩
  have hD : D.card = A.card + A'.card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext p
      simp only [D, A, A', mem_filter, mem_union]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases lt_or_gt_of_ne h2 with h | h
        · exact Or.inl ⟨h1, h, h3⟩
        · exact Or.inr ⟨h1, h, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2.ne, h3⟩
        · exact ⟨h1, h2.ne', h3⟩
    · rw [disjoint_left]
      intro p hp hp'
      simp only [A, A', mem_filter] at hp hp'
      exact lt_asymm hp.2.1 hp'.2.1
  have hDsum : D.card = ∑ x ∈ V, deg w V x := by
    rw [card_eq_sum_ones, sum_filter, sum_product_right]
    refine sum_congr rfl fun x _ => ?_
    unfold deg nbr
    rw [card_eq_sum_ones, sum_filter, ← sum_erase_add _ _ (‹x ∈ V›)]
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
    refine sum_congr rfl fun u hu => ?_
    simp [(mem_erase.1 hu).1]
  omega

/-- Removing a vertex `z ∈ V` removes exactly its `deg w V z` edges. -/
lemma edgeCount_erase (hw : ∀ a b, w a b = w b a) {V : Finset α} {z : α} (hz : z ∈ V) :
    edgeCount w V = edgeCount w (V.erase z) + deg w V z := by
  have h1 := two_mul_edgeCount w hw V
  have h2 := two_mul_edgeCount w hw (V.erase z)
  have h3 : ∑ x ∈ V, deg w V x = deg w V z + ∑ x ∈ V.erase z, deg w V x :=
    (add_sum_erase _ _ hz).symm
  have h4 : ∑ x ∈ V.erase z, deg w V x =
      ∑ x ∈ V.erase z, deg w (V.erase z) x + deg w V z := by
    rw [sum_congr rfl fun x _ => deg_erase w V z x, sum_add_distrib, ← card_filter]
    congr 1
    unfold deg
    congr 1
    ext x
    simp only [mem_filter, mem_erase, mem_nbr]
    constructor
    · rintro ⟨⟨hxz, hx⟩, -, hzx, hw'⟩
      exact ⟨hx, hxz, by rw [hw]; exact hw'⟩
    · rintro ⟨hx, hxz, hw'⟩
      exact ⟨⟨hxz, hx⟩, hz, Ne.symm hxz, by rw [hw]; exact hw'⟩
  omega

end Edges

/-! ### A forest bound -/

section Forest

variable (w : α → α → ℝ)

/-- The vertices `p ∈ S` that are the only `H`-neighbour of some vertex of `S`. -/
noncomputable def leafParents (w : α → α → ℝ) (H S : Finset α) : Finset α :=
  S.filter fun p => ∃ x ∈ S, nbr w H x = {p}

lemma mem_leafParents {H S : Finset α} {p : α} :
    p ∈ leafParents w H S ↔ p ∈ S ∧ ∃ x ∈ S, nbr w H x = {p} := mem_filter

/-- **Forest bound.** If every vertex of `S ⊆ H` has a neighbour in `H`, then
`|S| ≤ e(H) + |P|`, where `P = leafParents w H S` is the set of vertices of `S` that are the
only `H`-neighbour of some vertex of `S`. (Componentwise: a component `C` of `H` meeting `S`
that is not a tree contained in `S` has at least `|C ∩ S|` edges, and a tree contained in `S`
has `|C| - 1` edges and a leaf whose neighbour lies in `P`.) The proof avoids components: by
induction on `|H|`, delete a vertex outside `S` or in `P`; if there is none, then `S = H` has
minimum degree `≥ 2`. -/
theorem card_le_edgeCount_add_leafParents [LinearOrder α] (hw : ∀ a b, w a b = w b a)
    (H : Finset α) :
    ∀ S : Finset α, S ⊆ H → (∀ s ∈ S, (nbr w H s).Nonempty) →
      S.card ≤ edgeCount w H + (leafParents w H S).card := by
  induction H using Finset.strongInduction with
  | H H ih =>
  intro S hSH hS
  by_cases hz : ∃ z ∈ H, z ∉ S ∨ z ∈ leafParents w H S
  · obtain ⟨z, hzH, hz⟩ := hz
    set H' := H.erase z with hH'
    set S' := (S.erase z).filter fun s => (nbr w H' s).Nonempty with hS'
    set L := (S.erase z).filter fun s => ¬(nbr w H' s).Nonempty with hL
    set T := S'.filter fun x => x ∈ nbr w H z ∧ (nbr w H' x).card = 1 with hT
    have hS'H' : S' ⊆ H' := fun s hs => by
      have := (mem_filter.1 hs).1
      rw [mem_erase] at this ⊢
      exact ⟨this.1, hSH this.2⟩
    have ih' := ih H' (erase_ssubset hzH) S' hS'H' (fun s hs => (mem_filter.1 hs).2)
    have hcard : S'.card + L.card = (S.erase z).card := card_filter_add_card_filter_not _
    have he : edgeCount w H = edgeCount w H' + deg w H z := edgeCount_erase w hw hzH
    -- `T` and `L` are disjoint sets of neighbours of `z`
    have hTL : T.card + L.card ≤ deg w H z := by
      rw [← card_union_of_disjoint]
      · apply card_le_card
        intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact (mem_filter.1 hx).2.1
        · obtain ⟨hxSz, hxe⟩ := mem_filter.1 hx
          obtain ⟨u, hu⟩ := hS x (mem_of_mem_erase hxSz)
          rw [hH', nbr_erase, not_nonempty_iff_eq_empty] at hxe
          have huz : u = z := by
            by_contra huz
            have : u ∈ (nbr w H x).erase z := mem_erase.2 ⟨huz, hu⟩
            rw [hxe] at this
            simp at this
          subst huz
          exact nbr_symm w hw (hSH (mem_of_mem_erase hxSz)) hu
      · rw [disjoint_left]
        intro x hxT hxL
        exact (mem_filter.1 hxL).2 (mem_filter.1 (mem_filter.1 hxT).1).2
    have hP' : leafParents w H' S' ⊆ (leafParents w H S).erase z ∪ T.biUnion (nbr w H') := by
      intro p hp
      obtain ⟨hpS', x, hxS', hx⟩ := (mem_leafParents w).1 hp
      have hpz : p ≠ z := (mem_erase.1 (mem_filter.1 hpS').1).1
      by_cases hxH : nbr w H x = {p}
      · refine mem_union_left _ (mem_erase.2 ⟨hpz, (mem_leafParents w).2 ⟨?_, x, ?_, hxH⟩⟩)
        · exact mem_of_mem_erase (mem_filter.1 hpS').1
        · exact mem_of_mem_erase (mem_filter.1 hxS').1
      · refine mem_union_right _ (mem_biUnion.2 ⟨x, ?_, by rw [hx]; exact mem_singleton_self p⟩)
        refine mem_filter.2 ⟨hxS', ?_, by rw [hx]; rfl⟩
        have hzx : z ∈ nbr w H x := by
          by_contra hzx
          rw [hH', nbr_erase, erase_eq_of_notMem hzx] at hx
          exact hxH hx
        exact nbr_symm w hw (hSH (mem_of_mem_erase (mem_filter.1 hxS').1)) hzx
    have hQ : (T.biUnion (nbr w H')).card ≤ T.card := by
      refine card_biUnion_le.trans ?_
      rw [card_eq_sum_ones T]
      exact le_of_eq (sum_congr rfl fun x hx => (mem_filter.1 hx).2.2)
    have hP'card : (leafParents w H' S').card ≤ ((leafParents w H S).erase z).card + T.card :=
      (card_le_card hP').trans ((card_union_le _ _).trans (Nat.add_le_add_left hQ _))
    have hSz : S.card ≤ (S.erase z).card + if z ∈ S then 1 else 0 := by
      split_ifs with h
      · rw [card_erase_add_one h]
      · rw [erase_eq_of_notMem h, add_zero]
    have hPz : ((leafParents w H S).erase z).card + (if z ∈ leafParents w H S then 1 else 0) =
        (leafParents w H S).card := by
      split_ifs with h
      · exact card_erase_add_one h
      · rw [erase_eq_of_notMem h, add_zero]
    have hzz : (if z ∈ S then 1 else 0) ≤ (if z ∈ leafParents w H S then 1 else 0) := by
      by_cases h1 : z ∈ S
      · have h2 : z ∈ leafParents w H S := hz.resolve_left (not_not.2 h1)
        simp [h1, h2]
      · simp [h1]
    omega
  · push Not at hz
    have hdeg : ∀ x ∈ H, 2 ≤ deg w H x := by
      intro x hx
      obtain ⟨hxS, -⟩ := hz x hx
      have h1 : 0 < deg w H x := card_pos.2 (hS x hxS)
      by_contra h2
      have h3 : deg w H x = 1 := by omega
      obtain ⟨p, hp⟩ := card_eq_one.1 h3
      have hpH : p ∈ H := mem_of_mem_erase (nbr_subset w H x (hp ▸ mem_singleton_self p))
      exact (hz p hpH).2 ((mem_leafParents w).2 ⟨(hz p hpH).1, x, hxS, hp⟩)
    have h2 := two_mul_edgeCount w hw H
    have h3 : 2 * H.card ≤ ∑ x ∈ H, deg w H x := by
      rw [card_eq_sum_ones, mul_sum]
      exact sum_le_sum fun x hx => by simpa using hdeg x hx
    have h4 := card_le_card hSH
    omega

end Forest

/-! ### The potential `X = e + u + ℓ` -/

section Potential

variable (w : α → α → ℝ) (β : α → ℝ)

/-- The excess `δ_x = β x + ∑_{u ∈ V \ {x}} w u x`; `x` is balanced iff it vanishes. -/
noncomputable def excess (V : Finset α) (x : α) : ℝ := β x + ∑ u ∈ V.erase x, w u x

lemma balanced_iff_excess {V : Finset α} {x : α} :
    Balanced w β V x ↔ excess w β V x = 0 := Iff.rfl

lemma excess_erase {V : Finset α} {v x : α} (hv : v ∈ V) (hvx : v ≠ x) :
    excess w β V x = excess w β (V.erase v) x + w v x := by
  unfold excess
  have h := add_sum_erase (V.erase x) (fun u => w u x) (mem_erase.2 ⟨hvx, hv⟩)
  rw [erase_right_comm, ← h]
  ring

/-- If `v` is not adjacent to `x`, deleting `v` does not change whether `x` is balanced. -/
lemma balanced_erase_iff {V : Finset α} {v x : α} (hv : v ∈ V) (hvx : v ≠ x) (h0 : w v x = 0) :
    Balanced w β (V.erase v) x ↔ Balanced w β V x := by
  rw [balanced_iff_excess, balanced_iff_excess, excess_erase w β hv hvx, h0, add_zero]

/-- Contribution of a vertex to `u + ℓ`: `0` if balanced, `2` if unbalanced of degree `1`,
and `1` otherwise. -/
noncomputable def chi (V : Finset α) (x : α) : ℕ :=
  if Balanced w β V x then 0 else if deg w V x = 1 then 2 else 1

/-- The potential `X(V) = e(V) + u(V) + ℓ(V)`: edges, unbalanced vertices, and unbalanced
vertices of degree `1`. -/
noncomputable def potX [LinearOrder α] (V : Finset α) : ℕ :=
  edgeCount w V + ∑ x ∈ V, chi w β V x

lemma chi_le_two (V : Finset α) (x : α) : chi w β V x ≤ 2 := by
  unfold chi
  split_ifs <;> omega

lemma one_le_chi {V : Finset α} {x : α} (h : ¬Balanced w β V x) : 1 ≤ chi w β V x := by
  unfold chi
  split_ifs <;> omega

lemma chi_of_two_le {V : Finset α} {x : α} (h : ¬Balanced w β V x) (hd : 2 ≤ deg w V x) :
    chi w β V x = 1 := by
  unfold chi
  split_ifs <;> omega

lemma chi_balanced {V : Finset α} {x : α} (h : Balanced w β V x) : chi w β V x = 0 := by
  simp [chi, h]

lemma chi_erase_of_not_adj {V : Finset α} {v x : α} (hv : v ∈ V) (hvx : v ≠ x)
    (h0 : w v x = 0) : chi w β (V.erase v) x = chi w β V x := by
  have hn : v ∉ nbr w V x := fun h => ((mem_nbr w).1 h).2.2 h0
  unfold chi
  rw [balanced_erase_iff w β hv hvx h0, deg_erase_of_notMem w hn]

/-- A balanced neighbour `z` of `v` becomes unbalanced when `v` is deleted. -/
lemma chi_erase_of_balanced_nbr (hw : ∀ a b, w a b = w b a) {V : Finset α} {v z : α}
    (hv : v ∈ V) (hz : z ∈ nbr w V v) (hbz : Balanced w β V z) :
    chi w β (V.erase v) z = if deg w V z = 2 then 2 else 1 := by
  obtain ⟨hzV, hzv, hwz⟩ := (mem_nbr w).1 hz
  have hnb : ¬Balanced w β (V.erase v) z := by
    intro h
    rw [balanced_iff_excess] at h hbz
    rw [excess_erase w β hv (Ne.symm hzv), h, zero_add, hw] at hbz
    exact hwz hbz
  have hd := deg_erase_of_mem w (nbr_symm w hw hv hz)
  unfold chi
  simp only [hnb, ite_false]
  split_ifs <;> omega

/-- The vertex-deletion formula: for a balanced `v ∈ V`,
`X(V) - X(V - v) = ∑_{z ∈ N(v)} (1 + χ_V(z) - χ_{V-v}(z))`. -/
lemma potX_sub [LinearOrder α] (hw : ∀ a b, w a b = w b a) {V : Finset α} {v : α}
    (hv : v ∈ V) (hb : Balanced w β V v) :
    (potX w β V : ℝ) - potX w β (V.erase v) =
      ∑ z ∈ nbr w V v, (1 + (chi w β V z : ℝ) - chi w β (V.erase v) z) := by
  have he := edgeCount_erase w hw hv
  have hsum : ∑ z ∈ V, (chi w β V z : ℝ) = ∑ z ∈ V.erase v, (chi w β V z : ℝ) := by
    rw [← add_sum_erase _ _ hv, chi_balanced w β hb]
    simp
  have hsub : ∑ z ∈ V.erase v, ((chi w β V z : ℝ) - chi w β (V.erase v) z) =
      ∑ z ∈ nbr w V v, ((chi w β V z : ℝ) - chi w β (V.erase v) z) := by
    refine (sum_subset (nbr_subset w V v) fun z hz hzn => ?_).symm
    have hvz : w v z = 0 := by
      by_contra h
      exact hzn ((mem_nbr w).2 ⟨mem_of_mem_erase hz, (mem_erase.1 hz).1, by rw [hw]; exact h⟩)
    rw [chi_erase_of_not_adj w β hv (mem_erase.1 hz).1.symm hvz, sub_self]
  have hrhs : ∑ z ∈ nbr w V v, (1 + (chi w β V z : ℝ) - chi w β (V.erase v) z) =
      (deg w V v : ℝ) + ∑ z ∈ nbr w V v, ((chi w β V z : ℝ) - chi w β (V.erase v) z) := by
    rw [deg, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    push_cast
    ring
  unfold potX
  rw [he, hrhs, ← hsub, sum_sub_distrib]
  push_cast
  rw [hsum]
  ring

end Potential

/-! ### Charging -/

section Charging

variable (w : α → α → ℝ) (β : α → ℝ)

/-- `λ^c_v`: the number of balanced `x ∈ V` whose neighbourhood is exactly `{c, v}`. -/
noncomputable def lam (V : Finset α) (c v : α) : ℕ :=
  (V.filter fun x => Balanced w β V x ∧ nbr w V x = {c, v}).card

/-- The change `c_{vz} = 1 + χ_V(z) - χ_{V-v}(z)` caused at a neighbour `z` by deleting `v`. -/
noncomputable def gain (V : Finset α) (v z : α) : ℝ :=
  1 + (chi w β V z : ℝ) - chi w β (V.erase v) z

lemma gain_le_three (V : Finset α) (v z : α) : gain w β V v z ≤ 3 := by
  unfold gain
  have h1 : (chi w β V z : ℝ) ≤ 2 := by exact_mod_cast chi_le_two w β V z
  have h2 : (0 : ℝ) ≤ chi w β (V.erase v) z := Nat.cast_nonneg _
  linarith

lemma gain_le_two {V : Finset α} {v c : α} (hc : ¬Balanced w β V c) (hd : 2 ≤ deg w V c) :
    gain w β V v c ≤ 2 := by
  unfold gain
  rw [chi_of_two_le w β hc hd]
  have h2 : (0 : ℝ) ≤ chi w β (V.erase v) c := Nat.cast_nonneg _
  push_cast
  linarith

lemma gain_balanced (hw : ∀ a b, w a b = w b a) {V : Finset α} {v z : α} (hv : v ∈ V)
    (hz : z ∈ nbr w V v) (hbz : Balanced w β V z) :
    gain w β V v z = -(if deg w V z = 2 then 1 else 0) := by
  unfold gain
  rw [chi_balanced w β hbz, chi_erase_of_balanced_nbr w β hw hv hz hbz]
  split_ifs <;> norm_num

/-- The sets counted by `λ^c_v`, for the unbalanced neighbours `c` of `v`, are disjoint sets of
balanced neighbours of `v` of degree `2`. -/
lemma sum_lam_le (hw : ∀ a b, w a b = w b a) {V : Finset α} {v : α} :
    ∑ c ∈ (nbr w V v).filter (fun c => ¬Balanced w β V c), lam w β V c v ≤
      (((nbr w V v).filter (Balanced w β V)).filter fun z => deg w V z = 2).card := by
  unfold lam
  rw [← card_biUnion]
  · apply card_le_card
    intro x hx
    obtain ⟨c, hc, hx⟩ := mem_biUnion.1 hx
    obtain ⟨hxV, hbx, hnx⟩ := mem_filter.1 hx
    have hcv : c ≠ v := ((mem_nbr w).1 (mem_filter.1 hc).1).2.1
    have hvx : v ∈ nbr w V x := by rw [hnx]; simp
    refine mem_filter.2 ⟨mem_filter.2 ⟨nbr_symm w hw hxV hvx, hbx⟩, ?_⟩
    unfold deg
    rw [hnx, card_pair_eq_two_iff.2 hcv]
  · intro c hc c' _ hne
    show Disjoint _ _
    rw [disjoint_left]
    intro x hx hx'
    have h1 := (mem_filter.1 hx).2.2
    have h2 := (mem_filter.1 hx').2.2
    have hcv : c ≠ v := ((mem_nbr w).1 (mem_filter.1 (mem_coe.1 hc)).1).2.1
    have : c ∈ ({c', v} : Finset α) := by rw [← h2, h1]; simp
    simp only [mem_insert, mem_singleton] at this
    tauto

/-- For balanced `v`: `X(V) - X(V-v) ≤ ∑_{c ∈ N(v) unbalanced} (c_{vc} - λ^c_v)`. -/
lemma potX_sub_le [LinearOrder α] (hw : ∀ a b, w a b = w b a) {V : Finset α} {v : α}
    (hv : v ∈ V) (hb : Balanced w β V v) :
    (potX w β V : ℝ) - potX w β (V.erase v) ≤
      ∑ c ∈ (nbr w V v).filter (fun c => ¬Balanced w β V c),
        (gain w β V v c - lam w β V c v) := by
  rw [potX_sub w β hw hv hb]
  change ∑ z ∈ nbr w V v, gain w β V v z ≤ _
  rw [← sum_filter_add_sum_filter_not (nbr w V v) (Balanced w β V), sum_sub_distrib]
  have h1 : ∑ z ∈ (nbr w V v).filter (Balanced w β V), gain w β V v z =
      -((((nbr w V v).filter (Balanced w β V)).filter fun z => deg w V z = 2).card : ℝ) := by
    rw [sum_congr rfl fun z hz =>
      gain_balanced w β hw hv (mem_filter.1 hz).1 (mem_filter.1 hz).2, sum_neg_distrib,
      sum_boole]
  have h2 : (∑ c ∈ (nbr w V v).filter (fun c => ¬Balanced w β V c), (lam w β V c v : ℝ)) ≤
      ((((nbr w V v).filter (Balanced w β V)).filter fun z => deg w V z = 2).card : ℝ) := by
    exact_mod_cast sum_lam_le w β hw
  rw [h1]
  linarith

end Charging

/-! ### The bound `D_c ≤ 1` -/

section Local

variable [LinearOrder α] (w : α → α → ℝ) (β : α → ℝ)

/-- **Key lower bound.** Let `v` be a neighbour of `c` in `V`, `W = V - v`, `H = W - c`. Then
`X(W) + |N(c) ∩ U| + |F| + 3 ≥ 2 deg c`, where `U` is the set of unbalanced vertices and
`F = {v' ∈ N(c) ∩ B : λ^c_{v'} ≥ 1}`.

Each `x ∈ N_W(c)` is unbalanced in `W`; or balanced in `W` and adjacent to `v`, hence in
`N(c) ∩ U`; or balanced of degree `1` in `W`, hence `x = y`; or in the set `S` of balanced
vertices of degree `≥ 2` in `W` not adjacent to `v`. The forest bound gives `|S| ≤ e(H) + |P|`
with `P ⊆ F`, and `X(W) ≥ e(H) + (deg c - 1) + #(unbalanced in N_W(c))`. -/
lemma key_bound (hw : ∀ a b, w a b = w b a) (y : α) (hβ : ∀ v, v ≠ y → β v = 0)
    {V : Finset α} {c v : α} (hc : c ∈ V) (hvc : v ∈ nbr w V c) :
    2 * deg w V c ≤ potX w β (V.erase v) + ((nbr w V c).filter fun x => ¬Balanced w β V x).card +
      (((nbr w V c).filter (Balanced w β V)).filter fun v' => 1 ≤ lam w β V c v').card + 3 := by
  obtain ⟨hvV, hvc', -⟩ := (mem_nbr w).1 hvc
  set W := V.erase v with hW
  set H := W.erase c with hH
  have hcW : c ∈ W := mem_erase.2 ⟨Ne.symm hvc', hc⟩
  have hdegW : deg w W c + 1 = deg w V c := deg_erase_of_mem w hvc
  have heW : edgeCount w W = edgeCount w H + deg w W c := edgeCount_erase w hw hcW
  set NU := (nbr w V c).filter fun x => ¬Balanced w β V x with hNU
  set F := ((nbr w V c).filter (Balanced w β V)).filter fun v' => 1 ≤ lam w β V c v' with hF
  set U' := (nbr w W c).filter fun x => ¬Balanced w β W x with hU'
  set A1 := (nbr w W c).filter fun x => Balanced w β W x ∧ w v x ≠ 0 with hA1
  set Y1 := (nbr w W c).filter fun x => Balanced w β W x ∧ w v x = 0 ∧ deg w W x < 2
    with hY1
  set S := (nbr w W c).filter fun x => Balanced w β W x ∧ w v x = 0 ∧ 2 ≤ deg w W x with hS
  have hmem : ∀ x ∈ nbr w W c, x ∈ nbr w V c ∧ x ≠ v ∧ x ∈ V := by
    intro x hx
    rw [hW, nbr_erase] at hx
    obtain ⟨hxv, hx⟩ := mem_erase.1 hx
    exact ⟨hx, hxv, ((mem_nbr w).1 hx).1⟩
  -- unbalanced neighbours of `c` in `W` contribute to `u(W)`
  have hK2 : U'.card ≤ ∑ z ∈ W, chi w β W z := by
    calc U'.card = ∑ z ∈ U', 1 := card_eq_sum_ones _
      _ ≤ ∑ z ∈ U', chi w β W z := sum_le_sum fun z hz => one_le_chi w β (mem_filter.1 hz).2
      _ ≤ ∑ z ∈ W, chi w β W z := sum_le_sum_of_subset fun z hz =>
          mem_of_mem_erase (nbr_subset w W c (mem_filter.1 hz).1)
  -- the four-way split of `N_W(c)`
  have hK3 : (nbr w W c).card ≤ U'.card + A1.card + Y1.card + S.card := by
    have hsub : nbr w W c ⊆ U' ∪ A1 ∪ Y1 ∪ S := by
      intro x hx
      rcases em (Balanced w β W x) with h1 | h1
      · rcases em (w v x = 0) with h2 | h2
        · rcases lt_or_ge (deg w W x) 2 with h3 | h3
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, h1, h2, h3⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨hx, h1, h2, h3⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, h1, h2⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, h1⟩)))
    have := card_le_card hsub
    have := card_union_le (U' ∪ A1 ∪ Y1) S
    have := card_union_le (U' ∪ A1) Y1
    have := card_union_le U' A1
    omega
  -- balanced in `W` and adjacent to `v` means unbalanced in `V`
  have hK4 : A1.card ≤ NU.card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxN, hxB, hx0⟩ := mem_filter.1 hx
    obtain ⟨hxNV, hxv, -⟩ := hmem x hxN
    refine mem_filter.2 ⟨hxNV, fun h => hx0 ?_⟩
    rw [balanced_iff_excess] at h hxB
    rw [excess_erase w β hvV (Ne.symm hxv), hxB, zero_add] at h
    exact h
  -- a balanced vertex of degree `1` in `W` adjacent to `c` has `β ≠ 0`, so it is `y`
  have hK5 : Y1.card ≤ 1 := by
    have hy : ∀ x ∈ Y1, x = y := by
      intro x hx
      obtain ⟨hxN, hxB, -, hxd⟩ := mem_filter.1 hx
      have hcx : c ∈ nbr w W x := nbr_symm w hw hcW hxN
      have hpos : 0 < deg w W x := card_pos.2 ⟨c, hcx⟩
      obtain ⟨p, hp⟩ := card_eq_one.1 (show deg w W x = 1 by omega)
      have hpc : nbr w W x = {c} := by
        rw [hp] at hcx ⊢
        rw [mem_singleton.1 hcx]
      have hwcx : w c x ≠ 0 := ((mem_nbr w).1 hcx).2.2
      unfold Balanced at hxB
      rw [sum_erase_eq_sum_nbr, hpc, sum_singleton] at hxB
      by_contra hxy
      rw [hβ x hxy, zero_add] at hxB
      exact hwcx hxB
    exact card_le_one.2 fun a ha b hb => (hy a ha).trans (hy b hb).symm
  -- the forest bound on `S`
  have hK6 : S.card ≤ edgeCount w H + F.card := by
    have hSH : S ⊆ H := fun x hx => nbr_subset w W c (mem_filter.1 hx).1
    have hSne : ∀ s ∈ S, (nbr w H s).Nonempty := by
      intro s hs
      obtain ⟨-, -, -, hd⟩ := mem_filter.1 hs
      rw [← card_pos, hH, nbr_erase]
      have := pred_card_le_card_erase (s := nbr w W s) (a := c)
      unfold deg at hd
      omega
    have hP : leafParents w H S ⊆ F := by
      intro p hp
      obtain ⟨hpS, x, hxS, hx⟩ := (mem_leafParents w).1 hp
      obtain ⟨hpN, hpB, hp0, -⟩ := mem_filter.1 hpS
      obtain ⟨hxN, hxB, hx0, -⟩ := mem_filter.1 hxS
      obtain ⟨hpNV, hpv, -⟩ := hmem p hpN
      obtain ⟨hxNV, hxv, hxV⟩ := hmem x hxN
      have hpBV : Balanced w β V p := (balanced_erase_iff w β hvV (Ne.symm hpv) hp0).1 hpB
      have hxBV : Balanced w β V x := (balanced_erase_iff w β hvV (Ne.symm hxv) hx0).1 hxB
      refine mem_filter.2 ⟨mem_filter.2 ⟨hpNV, hpBV⟩, ?_⟩
      unfold lam
      refine card_pos.2 ⟨x, mem_filter.2 ⟨hxV, hxBV, ?_⟩⟩
      have hvx : v ∉ nbr w V x := fun h => ((mem_nbr w).1 h).2.2 hx0
      have hcx : c ∈ nbr w V x := nbr_symm w hw hc hxNV
      rw [hH, hW, nbr_erase, nbr_erase, erase_eq_of_notMem hvx] at hx
      rw [← insert_erase hcx, hx]
    have := card_le_edgeCount_add_leafParents w hw H S hSH hSne
    have := card_le_card hP
    omega
  have hcard : (nbr w W c).card = deg w W c := rfl
  unfold potX
  omega

/-- **`D_c ≤ 1`.** For an unbalanced `c ∈ V`, the total charge
`D_c = ∑_{v ∈ N(c) ∩ B} (c_{vc} - λ^c_v) / (3 + X(V - v))` is at most `1`. -/
lemma sum_charge_le_one (hw : ∀ a b, w a b = w b a) (y : α) (hβ : ∀ v, v ≠ y → β v = 0)
    {V : Finset α} {c : α} (hc : c ∈ V) (hcb : ¬Balanced w β V c) :
    ∑ v ∈ (nbr w V c).filter (Balanced w β V),
      (gain w β V v c - lam w β V c v) / (3 + (potX w β (V.erase v) : ℝ)) ≤ 1 := by
  set NB := (nbr w V c).filter (Balanced w β V) with hNB
  set NU := (nbr w V c).filter fun x => ¬Balanced w β V x with hNU
  have hr : NB.card + NU.card = deg w V c := card_filter_add_card_filter_not _
  rcases le_or_gt (deg w V c) 1 with hd | hd
  · -- `deg c ≤ 1`: at most one term, each at most `3 / 3`
    have hNB1 : NB.card ≤ 1 := by omega
    have hterm : ∀ v ∈ NB,
        (gain w β V v c - lam w β V c v) / (3 + (potX w β (V.erase v) : ℝ)) ≤ 1 := by
      intro v _
      have hX : (0 : ℝ) ≤ potX w β (V.erase v) := Nat.cast_nonneg _
      have hl : (0 : ℝ) ≤ lam w β V c v := Nat.cast_nonneg _
      have hg := gain_le_three w β V v c
      rw [div_le_one (by linarith)]
      linarith
    calc _ ≤ ∑ v ∈ NB, (1 : ℝ) := sum_le_sum hterm
      _ = NB.card := by simp
      _ ≤ 1 := by exact_mod_cast hNB1
  · -- `deg c ≥ 2`
    set F := NB.filter fun v' => 1 ≤ lam w β V c v' with hF
    have hFc : F.card ≤ NB.card := card_filter_le _ _
    set M : ℝ := 2 * NB.card + NU.card - F.card with hM
    have hM2 : (2 : ℝ) ≤ M := by
      have h1 : (2 : ℝ) ≤ NB.card + NU.card := by
        exact_mod_cast (show 2 ≤ NB.card + NU.card by omega)
      have h2 : (F.card : ℝ) ≤ NB.card := by exact_mod_cast hFc
      linarith
    have hterm : ∀ v ∈ NB,
        (gain w β V v c - lam w β V c v) / (3 + (potX w β (V.erase v) : ℝ)) ≤
          (if 1 ≤ lam w β V c v then (1 : ℝ) else 2) / M := by
      intro v hv
      have hK := key_bound w β hw y hβ hc (mem_filter.1 hv).1
      have hKr : M ≤ 3 + (potX w β (V.erase v) : ℝ) := by
        have h1 : ((2 * deg w V c : ℕ) : ℝ) ≤
            ((potX w β (V.erase v) + NU.card + F.card + 3 : ℕ) : ℝ) := by
          exact_mod_cast hK
        rw [← hr] at h1
        push_cast at h1
        linarith
      have hg := gain_le_two w β (v := v) hcb hd
      have hnum : gain w β V v c - lam w β V c v ≤ if 1 ≤ lam w β V c v then 1 else 2 := by
        split_ifs with h
        · have : (1 : ℝ) ≤ lam w β V c v := by exact_mod_cast h
          linarith
        · have : (0 : ℝ) ≤ lam w β V c v := Nat.cast_nonneg _
          linarith
      have hg0 : (0 : ℝ) ≤ if 1 ≤ lam w β V c v then 1 else 2 := by split_ifs <;> norm_num
      rcases le_or_gt (gain w β V v c - lam w β V c v) 0 with hn | hn
      · exact (div_nonpos_of_nonpos_of_nonneg hn (by linarith)).trans
          (div_nonneg hg0 (by linarith))
      · calc _ ≤ (gain w β V v c - lam w β V c v) / M :=
              div_le_div_of_nonneg_left hn.le (by linarith) hKr
          _ ≤ _ := div_le_div_of_nonneg_right hnum (by linarith)
    have hsum : ∑ v ∈ NB, (if 1 ≤ lam w β V c v then (1 : ℝ) else 2) =
        2 * NB.card - F.card := by
      rw [sum_ite, sum_const, sum_const]
      have h := card_filter_add_card_filter_not (s := NB) (fun v' => 1 ≤ lam w β V c v')
      have h' : (F.card : ℝ) + (NB.filter fun v' => ¬1 ≤ lam w β V c v').card = NB.card := by
        exact_mod_cast h
      simp only [nsmul_eq_mul, mul_one]
      linarith
    calc _ ≤ ∑ v ∈ NB, (if 1 ≤ lam w β V c v then (1 : ℝ) else 2) / M := sum_le_sum hterm
      _ = (2 * NB.card - F.card) / M := by rw [← sum_div, hsum]
      _ ≤ 1 := by
        rw [div_le_one (by linarith), hM]
        have : (0 : ℝ) ≤ NU.card := Nat.cast_nonneg _
        linarith

end Local

/-! ### The induction -/

section Main

variable [LinearOrder α] (w : α → α → ℝ) (β : α → ℝ)

/-- **`R ≤ u`.** Summing the vertex-deletion formula over the balanced vertices, charging each
term to the unbalanced neighbours, and using `D_c ≤ 1`:
`∑_{v ∈ B} (X(V) - X(V - v)) / (3 + X(V - v)) ≤ #(unbalanced vertices)`. -/
theorem sum_balanced_le (hw : ∀ a b, w a b = w b a) (y : α) (hβ : ∀ v, v ≠ y → β v = 0)
    (V : Finset α) :
    ∑ v ∈ V.filter (Balanced w β V),
      ((potX w β V : ℝ) - potX w β (V.erase v)) / (3 + (potX w β (V.erase v) : ℝ)) ≤
      (V.filter fun x => ¬Balanced w β V x).card := by
  calc _ ≤ ∑ v ∈ V.filter (Balanced w β V),
          ∑ c ∈ (nbr w V v).filter (fun c => ¬Balanced w β V c),
            (gain w β V v c - lam w β V c v) / (3 + (potX w β (V.erase v) : ℝ)) := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨hvV, hb⟩ := mem_filter.1 hv
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (potX_sub_le w β hw hvV hb) (by positivity)
    _ = ∑ c ∈ V.filter (fun x => ¬Balanced w β V x),
          ∑ v ∈ (nbr w V c).filter (Balanced w β V),
            (gain w β V v c - lam w β V c v) / (3 + (potX w β (V.erase v) : ℝ)) := by
        refine sum_comm' fun v c => ?_
        simp only [mem_filter, mem_nbr]
        constructor
        · rintro ⟨⟨hv, hb⟩, ⟨hc, hcv, hw'⟩, hcb⟩
          exact ⟨⟨⟨hv, Ne.symm hcv, by rw [hw]; exact hw'⟩, hb⟩, hc, hcb⟩
        · rintro ⟨⟨⟨hv, hvc, hw'⟩, hb⟩, hc, hcb⟩
          exact ⟨⟨hv, hb⟩, ⟨hc, Ne.symm hvc, by rw [hw]; exact hw'⟩, hcb⟩
    _ ≤ ∑ c ∈ V.filter (fun x => ¬Balanced w β V x), (1 : ℝ) := by
        refine sum_le_sum fun c hc => ?_
        obtain ⟨hcV, hcb⟩ := mem_filter.1 hc
        exact sum_charge_le_one w β hw y hβ hcV hcb
    _ = _ := by simp

/-- **The inequality (LI)** with the global potential `ψ(V) = 3 / (3 + X(V))`:
`∑_{v balanced} ψ(V - v) ≤ |V| ψ(V)`. -/
theorem sum_psi_le (hw : ∀ a b, w a b = w b a) (y : α) (hβ : ∀ v, v ≠ y → β v = 0)
    (V : Finset α) :
    ∑ v ∈ V, (if Balanced w β V v then 3 / (3 + (potX w β (V.erase v) : ℝ)) else 0) ≤
      V.card * (3 / (3 + (potX w β V : ℝ))) := by
  set X : ℝ := (potX w β V : ℝ) with hXdef
  have hX : 0 ≤ X := Nat.cast_nonneg _
  have key : ∀ v ∈ V.filter (Balanced w β V), 3 / (3 + (potX w β (V.erase v) : ℝ)) =
      3 / (3 + X) * (1 + (X - potX w β (V.erase v)) / (3 + (potX w β (V.erase v) : ℝ))) := by
    intro v _
    have : (0 : ℝ) ≤ potX w β (V.erase v) := Nat.cast_nonneg _
    field_simp
    ring
  rw [← sum_filter, sum_congr rfl key, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
    mul_one]
  have hR := sum_balanced_le w β hw y hβ V
  have hcard : ((V.filter (Balanced w β V)).card : ℝ) +
      (V.filter fun x => ¬Balanced w β V x).card = V.card := by
    exact_mod_cast card_filter_add_card_filter_not _
  have hpos : 0 < 3 / (3 + X) := by positivity
  rw [mul_comm (V.card : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  linarith

/-- **Random orders, potential form.** `φ(V) ≤ 3 / (3 + X(V))`. -/
theorem phi_le_psi (hw : ∀ a b, w a b = w b a) (y : α) (hβ : ∀ v, v ≠ y → β v = 0)
    (V : Finset α) : phi w β V ≤ 3 / (3 + (potX w β V : ℝ)) := by
  induction V using Finset.strongInduction with
  | H V ih =>
  rw [phi_eq]
  split_ifs with h
  · rw [card_eq_zero.1 h]
    simp [potX, edgeCount]
  · have hpos : (0 : ℝ) < V.card := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_iff₀ hpos]
    calc _ ≤ ∑ v ∈ V.attach,
          (if Balanced w β V v then 3 / (3 + (potX w β (V.erase v) : ℝ)) else 0) := by
          refine sum_le_sum fun v _ => ?_
          split_ifs
          · exact ih _ (erase_ssubset v.2)
          · exact le_rfl
      _ = ∑ v ∈ V, (if Balanced w β V v then 3 / (3 + (potX w β (V.erase v) : ℝ)) else 0) :=
          sum_attach V fun v =>
            if Balanced w β V v then 3 / (3 + (potX w β (V.erase v) : ℝ)) else 0
      _ ≤ _ := by rw [mul_comm]; exact sum_psi_le w β hw y hβ V

lemma edgeCount_le_potX (V : Finset α) : edgeCount w V ≤ potX w β V :=
  Nat.le_add_right _ _

end Main

end Psi

/-- **Theorem (random orders).** If `w` is symmetric and `β` vanishes off a single vertex `y`,
then the probability that a uniformly random order of `V` is valid is at most
`3 / (3 + e(V))`, where `e(V)` is the number of edges of the graph induced on `V`. -/
theorem phi_le_edgeCount {α : Type*} [DecidableEq α] [LinearOrder α]
    (w : α → α → ℝ) (hw : ∀ a b, w a b = w b a) (β : α → ℝ) (y : α)
    (hβ : ∀ v, v ≠ y → β v = 0) (V : Finset α) :
    phi w β V ≤ 3 / (3 + (edgeCount w V : ℝ)) := by
  refine (phi_le_psi w β hw y hβ V).trans ?_
  have h : (edgeCount w V : ℝ) ≤ potX w β V := by exact_mod_cast edgeCount_le_potX w β V
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

end ReluMax.Braid

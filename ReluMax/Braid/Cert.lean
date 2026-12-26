module

public import ReluMax.Braid.CertData
public import ReluMax.Braid.CertSound

@[expose] public section

/-!
# The certificate (paper, Proposition 6.9)

For every quadratic set function `g` on a `5`-set `U` that is a star or linear,
`cont(g) = ∑_π Y(v_g(π))`, the sum over the `120` orderings of `U`.

The kernel checks the sign trees of `ReluMax/Braid/CertData.lean` for the star at `4` and for
linear functions, on their sorted cones (`starTree_ok`, `linTree_ok`). Relabelling `U` reduces
every star and every linear function to these.
-/

open Finset

namespace ReluMax.Braid

namespace Cert

set_option maxRecDepth 100000 in
theorem starTree_ok : check .star starTree [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem linTree_ok : check .lin linTree [] = true := by decide +kernel

/-! ### Relabelling -/

lemma cont5_relabel (G : Finset (Fin 5) → ℝ) (σ : Equiv.Perm (Fin 5)) :
    cont5 (fun S => G (S.map σ.toEmbedding)) = cont5 G := by
  unfold cont5
  rw [← (Equiv.finsetCongr σ).sum_comp (fun S => (-1 : ℝ) ^ (5 - S.card) * relu (G S))]
  simp [Equiv.finsetCongr_apply]

set_option maxRecDepth 100000 in
lemma perms5_nodup : perms5.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
lemma perm_of_mem_perms5 : ∀ l ∈ perms5, l.Perm (List.finRange 5) := by decide +kernel

lemma mem_perms5 (l : List (Fin 5)) : l ∈ perms5 ↔ l.Perm (List.finRange 5) := by
  refine ⟨perm_of_mem_perms5 l, fun h => ?_⟩
  have hsub : perms5 ⊆ (List.finRange 5).permutations := fun l hl =>
    List.mem_permutations.mpr (perm_of_mem_perms5 l hl)
  have hp : perms5.Perm (List.finRange 5).permutations := by
    refine (perms5_nodup.subperm hsub).perm_of_length_le ?_
    rw [List.length_permutations, List.length_finRange]
    decide
  exact hp.mem_iff.mpr (List.mem_permutations.mpr h)

lemma perms5_map_perm (σ : Equiv.Perm (Fin 5)) : (perms5.map (List.map σ)).Perm perms5 := by
  have hinj : Function.Injective (List.map σ) := List.map_injective_iff.mpr σ.injective
  refine (List.perm_ext_iff_of_nodup (perms5_nodup.map hinj) perms5_nodup).mpr fun l => ?_
  rw [List.mem_map, mem_perms5]
  constructor
  · rintro ⟨l', hl', rfl⟩
    exact ((mem_perms5 l').mp hl' |>.map σ).trans σ.map_finRange_perm
  · intro h
    refine ⟨l.map σ.symm, (mem_perms5 _).mpr ((h.map σ.symm).trans
      (Equiv.Perm.map_finRange_perm σ.symm)), ?_⟩
    simp [List.map_map]

lemma chain5_relabel (G : Finset (Fin 5) → ℝ) (σ : Equiv.Perm (Fin 5)) :
    chain5 (fun S => G (S.map σ.toEmbedding)) = chain5 G := by
  unfold chain5
  have h : ∀ l : List (Fin 5), (fun i : Fin 4 => G ((l.take (i.val + 1)).toFinset.map
      σ.toEmbedding)) = fun i : Fin 4 => G ((l.map σ).take (i.val + 1)).toFinset := by
    intro l
    funext i
    congr 1
    ext x
    rw [Finset.mem_map_equiv, List.mem_toFinset, List.mem_toFinset, ← List.map_take,
      List.mem_map]
    constructor
    · intro hx; exact ⟨_, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  simp only [h]
  set F : List (Fin 5) → ℝ := fun l => Ycert fun i : Fin 4 => G (l.take (i.val + 1)).toFinset
  show (perms5.map fun l => F (l.map σ)).sum = (perms5.map F).sum
  rw [show (perms5.map fun l => F (l.map σ)) = (perms5.map (List.map σ)).map F by
    rw [List.map_map]; rfl]
  exact ((perms5_map_perm σ).map F).sum_eq

/-! ### Reduction to the sorted families -/

/-- A set function on `Fin 5` is a star at some `b` with weights `v`. -/
def IsStar5 (G : Finset (Fin 5) → ℝ) : Prop :=
  ∃ b : Fin 5, ∃ v : Fin 5 → ℝ, ∀ S, G S = if b ∈ S then 0 else ∑ c ∈ S, v c

/-- A set function on `Fin 5` is linear with weights summing to `0`. -/
def IsLin5 (G : Finset (Fin 5) → ℝ) : Prop :=
  ∃ v : Fin 5 → ℝ, ∑ c, v c = 0 ∧ ∀ S, G S = ∑ c ∈ S, v c

/-- A permutation of `Fin 4`, extended to `Fin 5` by fixing the last element. -/
def extendLast (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun x := if h : x.val < 4 then (π ⟨x.val, h⟩).castSucc else x
  invFun x := if h : x.val < 4 then (π.symm ⟨x.val, h⟩).castSucc else x
  left_inv x := by
    by_cases h : x.val < 4
    · simp [h]
    · simp [h]
  right_inv x := by
    by_cases h : x.val < 4
    · simp [h]
    · simp [h]

@[simp] lemma extendLast_four (π : Equiv.Perm (Fin 4)) : extendLast π 4 = 4 := by
  simp [extendLast]

@[simp] lemma extendLast_castSucc (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    extendLast π i.castSucc = (π i).castSucc := by
  simp [extendLast]

lemma sum_mem_fin5 (S : Finset (Fin 5)) (f : Fin 5 → ℝ) :
    ∑ x ∈ S, f x = (∑ i : Fin 4, if i.castSucc ∈ S then f i.castSucc else 0) +
      if (4 : Fin 5) ∈ S then f 4 else 0 := by
  have : ∑ x ∈ S, f x = ∑ x, if x ∈ S then f x else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [this, Fin.sum_univ_castSucc]
  rfl

lemma inCone_star (w : Fin 4 → ℝ) (hw : Monotone w) : InCone .star w := by
  have h01 := hw (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hw (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := hw (show (2 : Fin 4) ≤ 3 by decide)
  intro r hr
  simp only [cone, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [V4.dot] <;> linarith

lemma inCone_lin (w : Fin 4 → ℝ) (hw : Monotone w) (h3 : w 3 ≤ -(∑ i, w i)) :
    InCone .lin w := by
  have h01 := hw (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hw (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := hw (show (2 : Fin 4) ≤ 3 by decide)
  rw [Fin.sum_univ_four] at h3
  intro r hr
  simp only [cone, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [V4.dot] <;> linarith

theorem cert_star (G : Finset (Fin 5) → ℝ) (hG : IsStar5 G) : cont5 G = chain5 G := by
  obtain ⟨b, v, hv⟩ := hG
  set τ := Equiv.swap b 4
  set u : Fin 4 → ℝ := fun i => v (τ i.castSucc)
  set σ : Equiv.Perm (Fin 5) := (extendLast (Tuple.sort u)).trans τ
  set w : Fin 4 → ℝ := u ∘ Tuple.sort u
  have hσ4 : σ 4 = b := by
    simp [σ, τ]
  have hσc : ∀ i : Fin 4, v (σ i.castSucc) = w i := fun i => by
    simp [σ, w, u]
  have hfam : (fun S => G (S.map σ.toEmbedding)) = famG .star w := by
    funext S
    rw [hv, famG]
    have hb : (b ∈ S.map σ.toEmbedding) ↔ (4 : Fin 5) ∈ S := by
      rw [← hσ4]; simp
    by_cases h4 : (4 : Fin 5) ∈ S
    · simp only [hb, h4, ite_true]
    · simp only [hb, h4, ite_false, Finset.sum_map, Equiv.coe_toEmbedding]
      rw [sum_mem_fin5]
      simp [h4, hσc]
  rw [← cont5_relabel G σ, ← chain5_relabel G σ, hfam]
  exact cert_of_check .star starTree starTree_ok w (inCone_star w (Tuple.monotone_sort u))

theorem cert_lin (G : Finset (Fin 5) → ℝ) (hG : IsLin5 G) : cont5 G = chain5 G := by
  obtain ⟨v, hsum, hv⟩ := hG
  set σ := Tuple.sort v
  set w : Fin 4 → ℝ := fun i => v (σ i.castSucc)
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have h4 : v (σ 4) = -(∑ i, w i) := by
    have h := hsum
    rw [← Equiv.sum_comp σ v, Fin.sum_univ_castSucc] at h
    simp only [w]
    change _ + v (σ 4) = 0 at h
    linarith
  have hfam : (fun S => G (S.map σ.toEmbedding)) = famG .lin w := by
    funext S
    rw [hv, famG, Finset.sum_map, sum_mem_fin5]
    simp [w, h4]
  rw [← cont5_relabel G σ, ← chain5_relabel G σ, hfam]
  refine cert_of_check .lin linTree linTree_ok w (inCone_lin w ?_ ?_)
  · intro i j hij
    exact hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
  · rw [← h4]
    exact hmono (show (3 : Fin 4).castSucc ≤ 4 by decide)

end Cert

open Cert

/-! ### Quadratic set functions on a `5`-set -/

variable {d : ℕ}

/-- The pull-back of `g` along the increasing enumeration of `U`. -/
noncomputable def pullback (g : Quad d) (U : Finset (Fin d)) (hU : U.card = 5)
    (S : Finset (Fin 5)) : ℝ :=
  g.eval (S.map (U.orderEmbOfFin hU).toEmbedding)

lemma chainSum_eq (g : Quad d) (U : Finset (Fin d)) (hU : U.card = 5) :
    chainSum g U hU = chain5 (pullback g U hU) := rfl

lemma contOn_eq (g : Quad d) (U : Finset (Fin d)) (hU : U.card = 5) :
    g.contOn U = cont5 (pullback g U hU) := by
  set e := (U.orderEmbOfFin hU).toEmbedding
  have hUe : U = univ.map e := (map_orderEmbOfFin_univ U hU).symm
  have hpow : U.powerset = (univ : Finset (Finset (Fin 5))).map
      ⟨fun S => S.map e, fun S T h => Finset.map_injective e h⟩ := by
    ext T
    rw [mem_powerset, mem_map]
    constructor
    · intro hT
      rw [hUe] at hT
      obtain ⟨S, -, rfl⟩ := Finset.subset_map_iff.mp hT
      exact ⟨S, mem_univ _, rfl⟩
    · rintro ⟨S, -, rfl⟩
      rw [hUe]
      exact Finset.map_subset_map.mpr (subset_univ S)
  rw [Quad.contOn, hpow, Finset.sum_map, cont5]
  refine Finset.sum_congr rfl fun S _ => ?_
  show (-1 : ℝ) ^ (U.card - (S.map e).card) * relu (g.eval (S.map e)) =
    (-1) ^ (5 - S.card) * relu (pullback g U hU S)
  rw [Finset.card_map, hU]
  rfl

lemma pullback_cheap (g : Quad d) (U : Finset (Fin d)) (hU : U.card = 5) (h : g.CheapOn U) :
    IsStar5 (pullback g U hU) ∨ IsLin5 (pullback g U hU) := by
  set e := (U.orderEmbOfFin hU).toEmbedding
  have hUe : U = univ.map e := (map_orderEmbOfFin_univ U hU).symm
  have hsub : ∀ S : Finset (Fin 5), S.map e ⊆ U := fun S => by
    rw [hUe]; exact Finset.map_subset_map.mpr (subset_univ S)
  rcases h with ⟨b, hb, w, hw⟩ | ⟨w, hw0, hw⟩
  · left
    rw [hUe, mem_map] at hb
    obtain ⟨j, -, rfl⟩ := hb
    refine ⟨j, w ∘ e, fun S => ?_⟩
    rw [pullback, hw _ (hsub S), Finset.sum_map]
    simp [e]
  · right
    refine ⟨w ∘ e, ?_, fun S => ?_⟩
    · rw [hUe, Finset.sum_map] at hw0
      simpa using hw0
    · rw [pullback, hw _ (hsub S), Finset.sum_map]
      rfl

/-- **Paper, Proposition 6.9.** For a star or linear `g` on a `5`-set `U`,
`cont(g) = ∑_π Y(v_g(π))`. -/
theorem contOn_eq_chainSum (g : Quad d) (U : Finset (Fin d)) (hU : U.card = 5)
    (h : g.CheapOn U) : g.contOn U = chainSum g U hU := by
  rw [contOn_eq g U hU, chainSum_eq g U hU]
  rcases pullback_cheap g U hU h with hs | hl
  · exact cert_star _ hs
  · exact cert_lin _ hl

end ReluMax.Braid

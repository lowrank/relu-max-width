module

public import ReluMax.Network
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section

/-!
# The global antipodal bound: `μ(max_d) ≥ ⌈d/2⌉ - 1` and `w₂ ≥ ⌈d/2⌉`

The odd part of a homogeneous one-hidden-layer function is linear (`R1h_parity`). If
`max_d = h + ∑_{k ∈ s} c_k |g_k|` with `h, g_k ∈ R1h`, let `V` be the common kernel of the odd
parts of the `g_k`. On `V` every `|g_k|` is even, so `max_d(x) + min_d(x)` is linear on `V`.
This forces `dim V ≤ ⌊d/2⌋ + 1` (`finrank_le_of_maxd_odd`), while `codim V ≤ #s`.

* `two_mul_finrank_le`: if `max x + min x = 0` on a subspace `V ≤ ℝ^d`, then `2 dim V ≤ d`.
* `finrank_le_of_maxd_odd`: if `max x + min x` is linear on `V`, then `dim V ≤ ⌊d/2⌋ + 1`.
* `mu_maxd_half`: `¬ AbsRep max_d m` whenever `2m + 3 ≤ d`, i.e. `μ(max_d) ≥ ⌈d/2⌉ - 1`.
* `Net.width_lower_half`: a network computing `max_d` exactly on `ℝ^d` has `w₂ ≥ ⌈d/2⌉`.
-/

open Finset Module

namespace ReluMax

variable {d : ℕ}

/-- The linear functional `x ↦ w ⬝ᵥ x`. -/
def dotL (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := w ⬝ᵥ x
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

@[simp] lemma dotL_apply (w x : Fin d → ℝ) : dotL w x = w ⬝ᵥ x := rfl

/-- The coordinate functional `x ↦ x a`. -/
def coordL (a : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a

@[simp] lemma coordL_apply (a : Fin d) (x : Fin d → ℝ) : coordL a x = x a := rfl

/-- Cutting a subspace by one hyperplane lowers its dimension by at most one. -/
lemma finrank_le_inf_ker_add_one (V : Submodule ℝ (Fin d → ℝ)) (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    finrank ℝ V ≤ finrank ℝ ↥(V ⊓ LinearMap.ker f) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker f)
  have h2 := Submodule.finrank_le (V ⊔ LinearMap.ker f)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 : finrank ℝ (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self ℝ).le
  omega

/-! ### Symmetric subspaces -/

/-- On `V`, the maximum and the minimum of the coordinates indexed by `I` add up to `0`,
phrased without `sup'`: each `x i` has a partner `x j` with `x i + x j ≤ 0`, and one with
`x i + x j ≥ 0`. -/
def SymOn (I : Finset (Fin d)) (V : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∀ x ∈ V, ∀ i ∈ I, (∃ j ∈ I, x i + x j ≤ 0) ∧ (∃ j ∈ I, 0 ≤ x i + x j)

/-- The coordinates indexed by `I` determine the points of `V`. -/
def InjOn' (I : Finset (Fin d)) (V : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∀ x ∈ V, (∀ i ∈ I, x i = 0) → x = 0

/-- Deleting coordinates that vanish on `V` keeps `SymOn`: a partner `j` that was deleted
has `x j = 0`, and then `i` is its own partner. -/
lemma SymOn.restrict {I I' : Finset (Fin d)} {V V' : Submodule ℝ (Fin d → ℝ)} (h : SymOn I V)
    (hsub : I' ⊆ I) (hV : V' ≤ V) (hz : ∀ x ∈ V', ∀ j ∈ I, j ∉ I' → x j = 0) :
    SymOn I' V' := by
  intro x hx i hi
  obtain ⟨⟨j, hj, h1⟩, ⟨j', hj', h2⟩⟩ := h x (hV hx) i (hsub hi)
  constructor
  · by_cases hjI : j ∈ I'
    · exact ⟨j, hjI, h1⟩
    · exact ⟨i, hi, by linarith [hz x hx j hj hjI]⟩
  · by_cases hjI : j' ∈ I'
    · exact ⟨j', hjI, h2⟩
    · exact ⟨i, hi, by linarith [hz x hx j' hj' hjI]⟩

lemma InjOn'.restrict {I I' : Finset (Fin d)} {V V' : Submodule ℝ (Fin d → ℝ)} (h : InjOn' I V)
    (hV : V' ≤ V) (hz : ∀ x ∈ V', ∀ j ∈ I, j ∉ I' → x j = 0) : InjOn' I' V' := by
  intro x hx h0
  refine h x (hV hx) fun i hi => ?_
  by_cases hiI : i ∈ I'
  · exact h0 i hiI
  · exact hz x hx i hi hiI

/-- **Pairing.** On a nonzero symmetric subspace some pair of coordinates (possibly equal)
satisfies `x a + x b = 0` identically. Each point pairs its argmax with its argmin, and a
real vector space is not a finite union of proper subspaces. -/
lemma SymOn.exists_pair {I : Finset (Fin d)} {V : Submodule ℝ (Fin d → ℝ)} (hS : SymOn I V)
    (hI : InjOn' I V) (hV : V ≠ ⊥) : ∃ a ∈ I, ∃ b ∈ I, ∀ x ∈ V, x a + x b = 0 := by
  classical
  have hIne : I.Nonempty := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · exact absurd (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℝ).mpr
        (hI x hx (by simp))) hV
    · exact h
  by_contra hcon
  push Not at hcon
  -- the kernels of `x ↦ x a + x b`, as subspaces of `V`
  let p : ↥(I ×ˢ I) → Submodule ℝ ↥V := fun ab =>
    LinearMap.ker ((coordL ab.1.1 + coordL ab.1.2).comp V.subtype)
  have hp : ∀ ab, p ab ≠ ⊤ := by
    rintro ⟨⟨a, b⟩, hab⟩ htop
    rw [Finset.mem_product] at hab
    obtain ⟨x, hx, hne⟩ := hcon a hab.1 b hab.2
    have : (⟨x, hx⟩ : ↥V) ∈ p ⟨(a, b), Finset.mem_product.mpr hab⟩ := htop ▸ Submodule.mem_top
    simp [p] at this
    exact hne this
  have hcard : (Finset.univ : Finset ↥(I ×ˢ I)).card < ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top _
  obtain ⟨y, hy⟩ := (Set.ssubset_univ_iff.mp
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)) |>
    fun h => Set.ne_univ_iff_exists_notMem _ |>.mp h
  simp only [Set.mem_iUnion, not_exists] at hy
  obtain ⟨a, ha, hamax⟩ := I.exists_max_image (fun i => y.1 i) hIne
  obtain ⟨b, hb, hbmin⟩ := I.exists_min_image (fun i => y.1 i) hIne
  obtain ⟨⟨j, hj, h1⟩, -⟩ := hS y.1 y.2 a ha
  obtain ⟨-, ⟨j', hj', h2⟩⟩ := hS y.1 y.2 b hb
  have hsum : y.1 a + y.1 b = 0 := by
    linarith [hbmin j hj, hamax j' hj']
  exact hy ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩ (Finset.mem_univ _) (by simp [p, hsum])

/-- **Key lemma, induction form.** -/
lemma two_mul_finrank_le_aux (n : ℕ) : ∀ (I : Finset (Fin d)) (V : Submodule ℝ (Fin d → ℝ)),
    I.card ≤ n → SymOn I V → InjOn' I V → 2 * finrank ℝ V ≤ I.card := by
  classical
  induction n with
  | zero =>
    intro I V hn _ hI
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hI0
    have : V = ⊥ := eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℝ).mpr (hI x hx (by simp))
    subst this
    simp
  | succ n ih =>
    intro I V hn hS hI
    by_cases hV : V = ⊥
    · subst hV; simp
    obtain ⟨a, ha, b, hb, hab⟩ := hS.exists_pair hI hV
    by_cases heq : a = b
    · -- `x a = 0` on `V`: delete `a`
      subst heq
      have hza : ∀ x ∈ V, x a = 0 := fun x hx => by linarith [hab x hx]
      have hz : ∀ x ∈ V, ∀ j ∈ I, j ∉ I.erase a → x j = 0 := by
        intro x hx j hj hj'
        have : j = a := by by_contra hne; exact hj' (Finset.mem_erase.mpr ⟨hne, hj⟩)
        exact this ▸ hza x hx
      have hc := Finset.card_erase_of_mem ha
      have := ih (I.erase a) V (by omega) (hS.restrict (Finset.erase_subset a I) le_rfl hz)
        (hI.restrict le_rfl hz)
      omega
    · -- cut `V` by `x a = 0` (then also `x b = 0`) and delete `a, b`
      set V' := V ⊓ LinearMap.ker (coordL a) with hV'
      have hle : V' ≤ V := inf_le_left
      have hza : ∀ x ∈ V', x a = 0 ∧ x b = 0 := by
        intro x hx
        have hxa : x a = 0 := by simpa using (Submodule.mem_inf.mp hx).2
        exact ⟨hxa, by linarith [hab x (hle hx)]⟩
      have hz : ∀ x ∈ V', ∀ j ∈ I, j ∉ (I.erase a).erase b → x j = 0 := by
        intro x hx j hj hj'
        by_cases hja : j = a
        · exact hja ▸ (hza x hx).1
        · by_cases hjb : j = b
          · exact hjb ▸ (hza x hx).2
          · exact absurd (Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, hj⟩⟩) hj'
      have hc1 := Finset.card_erase_of_mem ha
      have hc2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm heq, hb⟩)
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨a, ha⟩
      have hpos' : 0 < (I.erase a).card := Finset.card_pos.mpr ⟨b,
        Finset.mem_erase.mpr ⟨Ne.symm heq, hb⟩⟩
      have := ih ((I.erase a).erase b) V' (by omega)
        (hS.restrict ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hle hz)
        (hI.restrict hle hz)
      have hdim := finrank_le_inf_ker_add_one V (coordL a)
      rw [← hV'] at hdim
      omega

/-- **Key lemma.** If `max x + min x = 0` for every `x` in a subspace `V ≤ ℝ^d`, then
`2 dim V ≤ d`. (Equality holds for `V = {x : x_{2i} + x_{2i+1} = 0 ∀ i}` when `d` is even.) -/
theorem two_mul_finrank_le [NeZero d] (V : Submodule ℝ (Fin d → ℝ))
    (hV : ∀ x ∈ V, maxd x = maxd (-x)) : 2 * finrank ℝ V ≤ d := by
  have hS : SymOn Finset.univ V := by
    intro x hx i _
    obtain ⟨j0, hj0⟩ := exists_eq_maxd (-x)
    obtain ⟨j1, hj1⟩ := exists_eq_maxd x
    have hneg : -x i ≤ maxd (-x) := le_maxd (-x) i
    simp only [Pi.neg_apply] at hj0 hneg
    refine ⟨⟨j0, Finset.mem_univ _, ?_⟩, ⟨j1, Finset.mem_univ _, ?_⟩⟩
    · linarith [le_maxd x i, hV x hx]
    · linarith [hV x hx]
  have hI : InjOn' Finset.univ V := fun x _ h0 => funext fun i => h0 i (Finset.mem_univ i)
  simpa using two_mul_finrank_le_aux d Finset.univ V (by simp) hS hI

/-- If `max x + min x` is linear on a subspace `V ≤ ℝ^d`, then `dim V ≤ ⌊d/2⌋ + 1`. -/
theorem finrank_le_of_maxd_odd [NeZero d] (V : Submodule ℝ (Fin d → ℝ)) (w : Fin d → ℝ)
    (hV : ∀ x ∈ V, maxd x - maxd (-x) = w ⬝ᵥ x) : finrank ℝ V ≤ d / 2 + 1 := by
  have h0 := two_mul_finrank_le (V ⊓ LinearMap.ker (dotL w)) fun x hx => by
    obtain ⟨hxV, hxk⟩ := Submodule.mem_inf.mp hx
    have : w ⬝ᵥ x = 0 := by simpa using hxk
    linarith [hV x hxV]
  have := finrank_le_inf_ker_add_one V (dotL w)
  omega

/-! ### The bounds -/

/-- **Global antipodal bound.** `μ(max_d) ≥ ⌈d/2⌉ - 1`: no representation
`max_d = h + ∑_{k ∈ s} c_k |g_k|` with `#s ≤ m` exists when `2m + 3 ≤ d`. -/
theorem mu_maxd_half [NeZero d] {m : ℕ} (hm : 2 * m + 3 ≤ d) : ¬ AbsRep (maxd (d := d)) m := by
  intro hrep
  obtain ⟨s, c, g, h, hs, hh, hg, e⟩ := hrep.absRepH maxd_posHomog
  choose w hw using fun k => R1h_parity (hg k)
  obtain ⟨wh, hwh⟩ := R1h_parity hh
  let L : (Fin d → ℝ) →ₗ[ℝ] (↥s → ℝ) := LinearMap.pi fun k => dotL (w k)
  have hV : ∀ x ∈ LinearMap.ker L, maxd x - maxd (-x) = wh ⬝ᵥ x := by
    intro x hx
    have hk : ∀ k ∈ s, g k (-x) = g k x := by
      intro k hk
      have h1 : w k ⬝ᵥ x = 0 := by
        have := congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩
        simpa [L] using this
      linarith [hw k x]
    have hsum : ∑ k ∈ s, c k * |g k (-x)| = ∑ k ∈ s, c k * |g k x| :=
      Finset.sum_congr rfl fun k hk' => by rw [hk k hk']
    rw [e x, e (-x), hsum]
    linarith [hwh x]
  have h1 := finrank_le_of_maxd_odd (LinearMap.ker L) wh hV
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 : finrank ℝ (LinearMap.range L) ≤ s.card :=
    (Submodule.finrank_le _).trans (by simp)
  simp only [Module.finrank_fin_fun] at h2
  omega

/-- **Global antipodal bound for networks.** A two-hidden-layer ReLU network computing `max_d`
exactly on `ℝ^d` has second hidden width `w₂ ≥ ⌈d/2⌉`, whatever its first width. -/
theorem Net.width_lower_half {w1 w2 : ℕ} [NeZero d] (N : Net d w1 w2)
    (hN : ∀ x, N.eval x = maxd x) : (d + 1) / 2 ≤ w2 := by
  have hpos := N.w2_pos hN
  by_contra hlt
  exact mu_maxd_half (d := d) (m := w2 - 1) (by omega) (N.absRep_of_exact hN)

end ReluMax

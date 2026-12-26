module

public import ReluMax.Antipodal
public import ReluMax.Examples

@[expose] public section

/-!
# Networks exact near a diagonal point, with or without skip connections

The network theorem of the paper in full:

* `Net.width_lower_half_local`: a two-hidden-layer network that computes `max_d` on a
  neighbourhood of a diagonal point `t·1` has `w2 ≥ ⌈d/2⌉`.
* `Net.width_lower_skip`: with affine skip connections from the input and from the first hidden
  layer, `w2 ≥ ⌈d/2⌉ - 1`.
* `Net.skip_sharp3`, `Net.skip_sharp4`: the skip bound is attained for `d = 3, 4`.
* `absRep_max1`, `absRep_max2`: `μ(max₁) = μ(max₂) = 0`.

The proof takes the germ at `t·1`: second-layer neurons that are positive there become linear,
negative ones vanish, and the neurons `Z` vanishing there keep their ReLU. On the common kernel of
the odd parts of the `Γ_k`, `k ∈ Z`, the function `max_d(x) - max_d(-x)` is linear (zero without
skip connections and positive neurons), and the dimension bounds of `Antipodal.lean` apply.
-/

open Finset Filter Topology Matrix Module

namespace ReluMax

namespace Net

variable {d w1 w2 : ℕ}

/-- The network with affine skip connections: `s` from the first hidden layer, `l` from the
input. -/
noncomputable def evalSkip (N : Net d w1 w2) (s : Fin w1 → ℝ) (l : Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  N.eval x + (∑ j, s j * relu (N.A j ⬝ᵥ x + N.a j) + l ⬝ᵥ x)

lemma skip_mem (N : Net d w1 w2) (s : Fin w1 → ℝ) (l : Fin d → ℝ) :
    (fun x => ∑ j, s j * relu (N.A j ⬝ᵥ x + N.a j) + l ⬝ᵥ x) ∈ R1 d := by
  have : (fun x => ∑ j, s j * relu (N.A j ⬝ᵥ x + N.a j) + l ⬝ᵥ x) =
      (∑ j, s j • fun x => relu (N.A j ⬝ᵥ x + N.a j)) + fun x => l ⬝ᵥ x := by
    funext x; simp [Finset.sum_apply]
  rw [this]
  exact (R1 d).add_mem ((R1 d).sum_mem fun j _ => (R1 d).smul_mem _ (ridge_mem_R1 _ _))
    (R1h_le_R1 (linear_mem_R1h l))

/-- **Germ at a diagonal point.** If `N + ψ` computes `max_d` near `t·1`, then on `ℝ^d`
`max_d = ∑_{k ∈ P} c_k Γ_k + ∑_{k ∈ Z} c_k σ(Γ_k) + Ψ`, where `P` and `Z` are the second-layer
neurons that are positive, respectively zero, at `t·1`, and `Ψ` is the germ of `ψ`. -/
theorem germ_diag [NeZero d] (N : Net d w1 w2) {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ R1 d) (t : ℝ)
    (hloc : ∀ᶠ x in 𝓝 (fun _ : Fin d => t), N.eval x + ψ x = maxd x) :
    ∃ (Γ : Fin w2 → (Fin d → ℝ) → ℝ) (Ψ : (Fin d → ℝ) → ℝ), (∀ k, Γ k ∈ R1h d) ∧ Ψ ∈ R1h d ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℝ), ψ ((fun _ => t) + z) = ψ (fun _ => t) + Ψ z) ∧
      ∀ z, maxd z = ∑ k ∈ univ.filter (fun k => 0 < N.pre k (fun _ => t)), N.c k * Γ k z +
        ∑ k ∈ univ.filter (fun k => N.pre k (fun _ => t) = 0), N.c k * relu (Γ k z) + Ψ z := by
  set q : Fin d → ℝ := fun _ => t with hq
  choose Γ hΓ eΓ using fun k => R1_germ (N.pre_mem k) q
  obtain ⟨Ψ, hΨ, eΨ⟩ := R1_germ hψ q
  refine ⟨Γ, Ψ, hΓ, hΨ, eΨ, ?_⟩
  set F : (Fin d → ℝ) → ℝ := fun z =>
    ∑ k ∈ univ.filter (fun k => 0 < N.pre k q), N.c k * Γ k z +
      ∑ k ∈ univ.filter (fun k => N.pre k q = 0), N.c k * relu (Γ k z) + Ψ z with hFdef
  have hF : PosHomog F := by
    intro r hr z
    simp only [hFdef, mul_add, Finset.mul_sum]
    rw [R1h_posHomog hΨ r hr]
    congr 2
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [R1h_posHomog (hΓ k) r hr]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [R1h_posHomog (hΓ k) r hr, relu_mul_of_nonneg hr]; ring
  suffices h : maxd = F from fun z => congrFun h z
  apply PosHomog.eq_of_eventuallyEq maxd_posHomog hF
  have hq0 : N.eval q + ψ q = t := by
    rw [hloc.self_of_nhds]; exact maxd_const t
  have hshift : Tendsto (fun z : Fin d → ℝ => q + z) (𝓝 0) (𝓝 q) :=
    (continuous_const.add continuous_id).tendsto' 0 q (add_zero q)
  have ev_sign : ∀ᶠ z in 𝓝 (0 : Fin d → ℝ), ∀ k,
      (0 < N.pre k q → 0 < N.pre k q + Γ k z) ∧ (N.pre k q < 0 → N.pre k q + Γ k z < 0) := by
    refine Filter.eventually_all.mpr fun k => ?_
    have hc : ContinuousAt (fun z => N.pre k q + Γ k z) 0 :=
      (continuous_const.add (R1h_continuous (hΓ k))).continuousAt
    have h0 : N.pre k q + Γ k 0 = N.pre k q := by rw [R1h_map_zero (hΓ k), add_zero]
    refine (Filter.Eventually.and ?_ ?_)
    · rcases lt_or_ge 0 (N.pre k q) with hp | hp
      · filter_upwards [continuousAt_const.eventually_lt hc (by rw [h0]; exact hp)] with z hz
        exact fun _ => hz
      · exact Eventually.of_forall fun z h => absurd h (not_lt.mpr hp)
    · rcases lt_or_ge (N.pre k q) 0 with hp | hp
      · filter_upwards [hc.eventually_lt continuousAt_const (by rw [h0]; exact hp)] with z hz
        exact fun _ => hz
      · exact Eventually.of_forall fun z h => absurd h (not_lt.mpr hp)
  filter_upwards [hshift.eventually hloc, ev_sign, eΨ, Filter.eventually_all.mpr eΓ]
    with z h1 h2 h3 h4
  -- `max_d (q + z) = t + max_d z`
  have hmax : maxd (q + z) = maxd z + t := by
    rw [add_comm, hq, maxd_add_const]
  -- each second-layer term
  have hterm : ∀ k, N.c k * relu (N.pre k (q + z)) =
      N.c k * relu (N.pre k q) +
        ((if 0 < N.pre k q then N.c k * Γ k z else 0) +
          (if N.pre k q = 0 then N.c k * relu (Γ k z) else 0)) := by
    intro k
    rw [h4 k]
    rcases lt_trichotomy (N.pre k q) 0 with hn | h0 | hp
    · simp only [not_lt.mpr hn.le, hn.ne, ite_false, relu_of_neg ((h2 k).2 hn), relu_of_neg hn]
      ring
    · simp only [h0, lt_irrefl, ite_false, ite_true, zero_add, relu_zero]; ring
    · simp only [hp, hp.ne', ite_true, ite_false, relu_of_pos ((h2 k).1 hp), relu_of_pos hp]; ring
  have hsum : N.eval (q + z) = N.eval q +
      (∑ k ∈ univ.filter (fun k => 0 < N.pre k q), N.c k * Γ k z +
        ∑ k ∈ univ.filter (fun k => N.pre k q = 0), N.c k * relu (Γ k z)) := by
    simp only [eval, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  show maxd z = F z
  simp only [hFdef]
  linarith

/-- **The dimension count.** If `max_d = ∑_{P} c_k Γ_k + ∑_{Z} c_k σ(Γ_k) + Ψ` on `ℝ^d` with
bias-free one-hidden-layer `Γ_k` and `Ψ`, then `d ≤ #Z + ⌊d/2⌋ + 1`; and `d ≤ 2 #Z` if
moreover `P = ∅` and `Ψ = 0`. -/
theorem card_bound [NeZero d] {ι : Type*} (P Z : Finset ι) (c : ι → ℝ)
    (Γ : ι → (Fin d → ℝ) → ℝ) (Ψ : (Fin d → ℝ) → ℝ) (hΓ : ∀ k, Γ k ∈ R1h d) (hΨ : Ψ ∈ R1h d)
    (e : ∀ z, maxd z = ∑ k ∈ P, c k * Γ k z + ∑ k ∈ Z, c k * relu (Γ k z) + Ψ z) :
    d ≤ Z.card + (d / 2 + 1) ∧ (P = ∅ → Ψ = 0 → d ≤ 2 * Z.card) := by
  choose w hw using fun k => R1h_parity (hΓ k)
  obtain ⟨wΨ, hwΨ⟩ := R1h_parity hΨ
  let L : (Fin d → ℝ) →ₗ[ℝ] (↥Z → ℝ) := LinearMap.pi fun k => dotL (w k)
  have hker : ∀ x ∈ LinearMap.ker L, ∀ k ∈ Z, Γ k (-x) = Γ k x := by
    intro x hx k hk
    have h1 : w k ⬝ᵥ x = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩
      simpa [L] using this
    linarith [hw k x]
  have hZsum : ∀ x ∈ LinearMap.ker L,
      ∑ k ∈ Z, c k * relu (Γ k (-x)) = ∑ k ∈ Z, c k * relu (Γ k x) := fun x hx =>
    Finset.sum_congr rfl fun k hk => by rw [hker x hx k hk]
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 : finrank ℝ (LinearMap.range L) ≤ Z.card :=
    (Submodule.finrank_le _).trans (by simp)
  simp only [Module.finrank_fin_fun] at h2
  constructor
  · let wP : Fin d → ℝ := ∑ k ∈ P, c k • w k + wΨ
    have hV : ∀ x ∈ LinearMap.ker L, maxd x - maxd (-x) = wP ⬝ᵥ x := by
      intro x hx
      rw [e x, e (-x), hZsum x hx]
      have hP : ∑ k ∈ P, c k * Γ k x - ∑ k ∈ P, c k * Γ k (-x) =
          ∑ k ∈ P, c k * (w k ⬝ᵥ x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [← hw k x]; ring
      have hwP : wP ⬝ᵥ x = ∑ k ∈ P, c k * (w k ⬝ᵥ x) + wΨ ⬝ᵥ x := by
        simp only [wP, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [hwP]
      linarith [hwΨ x]
    have h1 := finrank_le_of_maxd_odd (LinearMap.ker L) wP hV
    omega
  · intro hP hΨ0
    have hV : ∀ x ∈ LinearMap.ker L, maxd x = maxd (-x) := by
      intro x hx
      rw [e x, e (-x), hZsum x hx, hP, hΨ0]
      simp
    have h1 := two_mul_finrank_le (LinearMap.ker L) hV
    omega

/-- **Networks exact near a diagonal point.** A two-hidden-layer ReLU network that computes
`max_d` on an open set containing a point `t·1` has `w2 ≥ ⌈d/2⌉`, whatever `w1` is. -/
theorem width_lower_half_local [NeZero d] (N : Net d w1 w2) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {t : ℝ} (ht : (fun _ => t) ∈ U) (hN : ∀ x ∈ U, N.eval x = maxd x) :
    (d + 1) / 2 ≤ w2 := by
  have hloc : ∀ᶠ x in 𝓝 (fun _ : Fin d => t), N.eval x + (0 : (Fin d → ℝ) → ℝ) x = maxd x := by
    filter_upwards [hU.mem_nhds ht] with x hx
    simp [hN x hx]
  obtain ⟨Γ, Ψ, hΓ, hΨ, eΨ, e⟩ := N.germ_diag (R1 d).zero_mem t hloc
  have hΨ0 : Ψ = 0 := by
    apply PosHomog.eq_of_eventuallyEq (R1h_posHomog hΨ) (R1h_posHomog (R1h d).zero_mem)
    filter_upwards [eΨ] with z hz
    simpa using hz.symm
  obtain ⟨hA, hB⟩ := card_bound _ _ N.c Γ Ψ hΓ hΨ e
  set P := univ.filter (fun k => 0 < N.pre k (fun _ => t))
  set Z := univ.filter (fun k => N.pre k (fun _ => t) = 0)
  have hdisj : Disjoint P Z := by
    rw [Finset.disjoint_filter]
    intro k _ hk h0
    rw [h0] at hk
    exact lt_irrefl _ hk
  have hcard : P.card + Z.card ≤ w2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  rcases Finset.eq_empty_or_nonempty P with hP | hP
  · have := hB hP hΨ0
    omega
  · have := hP.card_pos
    omega

/-- **Skip connections.** With affine skip connections from the input and from the first hidden
layer, a network that computes `max_d` on an open set containing a point `t·1` has
`w2 ≥ ⌈d/2⌉ - 1`. -/
theorem width_lower_skip [NeZero d] (N : Net d w1 w2) (s : Fin w1 → ℝ) (l : Fin d → ℝ)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {t : ℝ} (ht : (fun _ => t) ∈ U)
    (hN : ∀ x ∈ U, N.evalSkip s l x = maxd x) :
    (d + 1) / 2 ≤ w2 + 1 := by
  have hloc : ∀ᶠ x in 𝓝 (fun _ : Fin d => t),
      N.eval x + (fun x => ∑ j, s j * relu (N.A j ⬝ᵥ x + N.a j) + l ⬝ᵥ x) x = maxd x := by
    filter_upwards [hU.mem_nhds ht] with x hx
    exact hN x hx
  obtain ⟨Γ, Ψ, hΓ, hΨ, -, e⟩ := N.germ_diag (N.skip_mem s l) t hloc
  obtain ⟨hA, -⟩ := card_bound _ _ N.c Γ Ψ hΓ hΨ e
  have hcard : (univ.filter (fun k => N.pre k (fun _ => t) = 0)).card ≤ w2 :=
    (Finset.card_le_univ _).trans (by simp)
  omega

/-! ### Sharpness of the skip bound for `d = 3, 4` -/

lemma maxd_three (x : Fin 3 → ℝ) : maxd x = max (max (x 0) (x 1)) (x 2) := by
  apply maxd_eq_of
  · intro i; fin_cases i <;> simp
  · rcases le_total (max (x 0) (x 1)) (x 2) with h | h
    · exact ⟨2, (max_eq_right h).symm⟩
    · rcases le_total (x 0) (x 1) with h' | h'
      · exact ⟨1, by rw [max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [max_eq_left h, max_eq_left h']⟩

lemma maxd_four (x : Fin 4 → ℝ) : maxd x = max (max (x 0) (x 1)) (max (x 2) (x 3)) := by
  apply maxd_eq_of
  · intro i; fin_cases i <;> simp
  · rcases le_total (max (x 0) (x 1)) (max (x 2) (x 3)) with h | h
    · rw [max_eq_right h]
      rcases le_total (x 2) (x 3) with h' | h'
      · exact ⟨3, (max_eq_right h').symm⟩
      · exact ⟨2, (max_eq_left h').symm⟩
    · rw [max_eq_left h]
      rcases le_total (x 0) (x 1) with h' | h'
      · exact ⟨1, (max_eq_right h').symm⟩
      · exact ⟨0, (max_eq_left h').symm⟩

lemma relu_add_eq_max (u v : ℝ) : relu (u - v) + v = max u v := by
  rcases le_total u v with h | h
  · rw [relu, max_eq_right (by linarith : u - v ≤ 0), max_eq_right h]; ring
  · rw [relu, max_eq_left (by linarith : 0 ≤ u - v), max_eq_left h]; ring

/-- `max₃ = x₃ + σ(m₁₂ - x₃)` with `m₁₂ = x₂ + σ(x₁ - x₂)`: one second-layer neuron. -/
noncomputable def net3 : Net 3 3 1 where
  A := !![1, -1, 0; 0, 1, -1; 0, -1, 1]
  a := 0
  B := !![1, 1, -1]
  b := 0
  c := 1
  c0 := 0

theorem skip_sharp3 (x : Fin 3 → ℝ) : net3.evalSkip 0 (Pi.single 2 1) x = maxd x := by
  rw [maxd_three, ← relu_add_eq_max (x 0) (x 1), ← relu_add_eq_max]
  simp [evalSkip, eval, pre, net3, dotProduct, Fin.sum_univ_three, Pi.single_apply,
    ← sub_eq_add_neg, neg_add_eq_sub]
  have := relu_sub_relu_neg (x 1 - x 2)
  rw [neg_sub] at this
  congr 1
  linarith

/-- `max₄ = m₃₄ + σ(m₁₂ - m₃₄)`, with `m₃₄` a skip connection: one second-layer neuron. -/
noncomputable def net4 : Net 4 4 1 where
  A := !![1, -1, 0, 0; 0, 0, 1, -1; 0, 1, 0, -1; 0, -1, 0, 1]
  a := 0
  B := !![1, -1, 1, -1]
  b := 0
  c := 1
  c0 := 0

theorem skip_sharp4 (x : Fin 4 → ℝ) :
    net4.evalSkip (Pi.single 1 1) (Pi.single 3 1) x = maxd x := by
  rw [maxd_four, ← relu_add_eq_max (x 0) (x 1), ← relu_add_eq_max (x 2) (x 3),
    ← relu_add_eq_max]
  simp [evalSkip, eval, pre, net4, dotProduct, Fin.sum_univ_four, Pi.single_apply,
    ← sub_eq_add_neg, neg_add_eq_sub]
  have := relu_sub_relu_neg (x 1 - x 3)
  rw [neg_sub] at this
  have key : relu (x 0 - x 1) - relu (x 2 - x 3) + relu (x 1 - x 3) - relu (x 3 - x 1) =
      relu (x 0 - x 1) + x 1 - (relu (x 2 - x 3) + x 3) := by linarith
  rw [key]

end Net

/-! ### `μ(max₁) = μ(max₂) = 0` -/

theorem absRep_max1 : AbsRep (maxd (d := 1)) 0 := by
  refine ⟨∅, 0, 0, fun x => x 0, le_rfl, ?_, fun _ => (R1 1).zero_mem, fun x => ?_⟩
  · have := linear_mem_R1h (n := 1) (Pi.single 0 1)
    convert R1h_le_R1 this using 1
    funext x; simp [dotProduct]
  · simp only [Finset.sum_empty, add_zero]
    exact maxd_eq_of (fun i => by fin_cases i; simp) ⟨0, rfl⟩

theorem absRep_max2 : AbsRep (maxd (d := 2)) 0 := by
  refine ⟨∅, 0, 0, fun x => max (x 0) (x 1), le_rfl, max_pair_mem 0 1,
    fun _ => (R1 2).zero_mem, fun x => ?_⟩
  simp only [Finset.sum_empty, add_zero]
  apply maxd_eq_of
  · intro i; fin_cases i <;> simp
  · rcases le_total (x 0) (x 1) with h | h
    · exact ⟨1, (max_eq_right h).symm⟩
    · exact ⟨0, (max_eq_left h).symm⟩

end ReluMax

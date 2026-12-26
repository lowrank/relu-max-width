module

public import ReluMax.Braid.Hub

@[expose] public section

/-!
# A quadratic bound for braid first layers (paper, Theorem 6.2)

* `surv_le` (paper, Theorem 6.12): every neuron `g` with `g(E) = 0` survives with probability at
  most `16720 / (n (n - 1))` on an `n`-set, `n ≥ 6` (Theorem 6.15 with the hub bound for reflected
  neurons).
* `card_bound_of_identity`: an identity `max_d = lov h + ∑_{k ∈ K} c_k σ(lov g_k)` on `ℝ^d` with
  reduced `g_k` and `d ≥ 5` has `d (d - 1) ≤ 16720 |K|`.
* `identity_of_braid` (paper, Lemma 6.5): a braid network (Definition 6.1) that computes `max_d`
  near a diagonal point gives such an identity, with `K` the second-layer neurons that vanish at
  that point.
* `braid_width`: `d (d - 1) ≤ 16720 w₂`.
-/

open Finset Filter Topology Matrix

namespace ReluMax.Braid

variable {d : ℕ}

/-! ### Theorem C and the set-function form -/

/-- **Paper, Theorem 6.12.** -/
theorem surv_le (E : Finset (Fin d)) (g : Quad d) (hE : 6 ≤ E.card) :
    surv g E ≤ 16720 / ((E.card : ℝ) * ((E.card : ℝ) - 1)) :=
  surv_le_of_reflected 16720 (by norm_num) (fun _ _ _ _ hE hr => surv_reflected_le hr hE)
    E.card (by omega) E g rfl

/-- **The set-function form of Theorem 6.2.** -/
theorem card_bound_of_identity {ι : Type*} [DecidableEq ι] (hd : 5 ≤ d) {K : Finset ι}
    {c : ι → ℝ} {g : ι → Quad d} (hid : Identity univ K c g)
    (hred : ∀ k ∈ K, (g k).eval univ = 0) : d * (d - 1) ≤ 16720 * K.card := by
  have hcard : (univ : Finset (Fin d)).card = d := by rw [card_univ, Fintype.card_fin]
  rcases Nat.eq_or_lt_of_le hd with h5 | h6
  · subst h5
    obtain ⟨k, hk, -⟩ := exists_not_cheap hcard hid
    have : 1 ≤ K.card := card_pos.mpr ⟨k, hk⟩
    omega
  have h1 := one_le_sum_surv d hd univ hcard K c g hid hred
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast h6
  have hden : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  have h2 : ∑ k ∈ K, surv (g k) univ ≤ K.card * (16720 / ((d : ℝ) * ((d : ℝ) - 1))) := by
    calc ∑ k ∈ K, surv (g k) univ ≤ ∑ _k ∈ K, 16720 / ((d : ℝ) * ((d : ℝ) - 1)) :=
          Finset.sum_le_sum fun k _ => by
            have := surv_le univ (g k) (by rw [hcard]; exact h6)
            rwa [hcard] at this
      _ = K.card * (16720 / ((d : ℝ) * ((d : ℝ) - 1))) := by rw [sum_const, nsmul_eq_mul]
  have h3 : (d : ℝ) * ((d : ℝ) - 1) ≤ 16720 * K.card := by
    have := h1.trans h2
    rw [mul_div_assoc', le_div_iff₀ hden, one_mul] at this
    linarith
  have h4 : ((d * (d - 1) : ℕ) : ℝ) ≤ ((16720 * K.card : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    exact h3
  exact_mod_cast h4

/-! ### Lovász extensions of linear functions, minima and braid hinges -/

/-- The linear set function `S ↦ ∑_{a ∈ S} v a`; its Lovász extension is `x ↦ v ⬝ᵥ x`. -/
def linQ (v : Fin d → ℝ) : Quad d := (v, 0)

lemma lovOn_linQ (v x : Fin d → ℝ) : (linQ v).lovOn univ x = v ⬝ᵥ x := by
  simp [linQ, Quad.lovOn, Quad.α, Quad.q, dotProduct]

/-- The quadratic `S ↦ [a ∈ S ∧ b ∈ S]`; its Lovász extension is `x ↦ min (x a) (x b)`. -/
def minQ (a b : Fin d) : Quad d :=
  (0, fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0)

lemma lovOn_minQ {a b : Fin d} (hab : a < b) (x : Fin d → ℝ) :
    (minQ a b).lovOn univ x = min (x a) (x b) := by
  simp only [minQ, Quad.lovOn, Quad.α, Quad.q, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      have : ¬ ((a = a ∧ j = b) ∨ (a = b ∧ j = a)) := by
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hjb h
        · exact hab.ne h
      rw [ite_eq_right_of_eq_false _ _ (eq_false this), zero_mul]
    · intro h; exact absurd (mem_filter.mpr ⟨mem_univ b, hab⟩) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j hj => ?_
    have hij := (mem_filter.mp hj).2
    have : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨h, -⟩ | ⟨rfl, rfl⟩)
      · exact hia h
      · exact absurd (hab.trans hij) (lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false this), zero_mul]
  · intro h; exact absurd (mem_univ a) h

lemma relu_sub_eq (u v : ℝ) : relu (u - v) = u - min u v := by
  unfold relu
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

/-- The hinge `x ↦ σ(s (x a - x b))` is the Lovász extension of a quadratic. -/
lemma exists_lov_hinge {a b : Fin d} (hab : a ≠ b) (s : ℝ) :
    ∃ φ : Quad d, ∀ x, relu (s * (x a - x b)) = φ.lovOn univ x := by
  have hmin : ∃ m : Quad d, ∀ x, min (x a) (x b) = m.lovOn univ x := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨minQ a b, fun x => (lovOn_minQ h x).symm⟩
    · exact ⟨minQ b a, fun x => by rw [lovOn_minQ h x, min_comm]⟩
  obtain ⟨m, hm⟩ := hmin
  rcases le_total 0 s with hs | hs
  · refine ⟨s • linQ (Pi.single a 1) + (-s) • m, fun x => ?_⟩
    rw [Quad.lovOn_add, Quad.lovOn_smul, Quad.lovOn_smul, lovOn_linQ, ← hm, relu_mul_of_nonneg hs,
      relu_sub_eq]
    simp [single_dotProduct]
    ring
  · refine ⟨(-s) • linQ (Pi.single b 1) + s • m, fun x => ?_⟩
    rw [Quad.lovOn_add, Quad.lovOn_smul, Quad.lovOn_smul, lovOn_linQ, ← hm,
      show s * (x a - x b) = (-s) * (x b - x a) by ring, relu_mul_of_nonneg (by linarith),
      relu_sub_eq, min_comm]
    simp [single_dotProduct]
    ring

lemma Quad.continuous_lovOn (g : Quad d) (U : Finset (Fin d)) : Continuous (g.lovOn U) := by
  unfold Quad.lovOn
  fun_prop

lemma Quad.lovOn_zero_pt (g : Quad d) (U : Finset (Fin d)) : g.lovOn U 0 = 0 := by
  simp [Quad.lovOn]

lemma Quad.lovOn_posHomog (g : Quad d) (U : Finset (Fin d)) : PosHomog (g.lovOn U) := by
  intro r hr z
  simp only [Quad.lovOn, Pi.smul_apply, smul_eq_mul, ← mul_min_of_nonneg _ _ hr, mul_add,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma braid_dot {a b : Fin d} (s : ℝ) (x : Fin d → ℝ) :
    (s • (Pi.single a 1 - Pi.single b 1)) ⬝ᵥ x = s * (x a - x b) := by
  simp [smul_dotProduct, sub_dotProduct, single_dotProduct]

/-- **Germ of a braid hinge at a diagonal point.** -/
lemma braid_hinge_germ {a b : Fin d} (hab : a ≠ b) (s β t : ℝ) :
    ∃ φ : Quad d, ∀ᶠ z in 𝓝 (0 : Fin d → ℝ),
      relu ((s • (Pi.single a 1 - Pi.single b 1)) ⬝ᵥ ((fun _ => t) + z) + β) =
        relu β + φ.lovOn univ z := by
  have hdot : ∀ z : Fin d → ℝ, (s • (Pi.single a 1 - Pi.single b 1)) ⬝ᵥ ((fun _ => t) + z) =
      s * (z a - z b) := fun z => by
    rw [braid_dot]; simp only [Pi.add_apply]; ring
  have hu : Continuous fun z : Fin d → ℝ => s * (z a - z b) := by fun_prop
  have hu0 : (fun z : Fin d → ℝ => s * (z a - z b)) 0 = 0 := by simp
  simp only [hdot]
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · refine ⟨0, ?_⟩
    filter_upwards [hu.continuousAt.eventually_lt continuousAt_const (by rw [hu0]; linarith :
      (fun z : Fin d → ℝ => s * (z a - z b)) 0 < -β)] with z hz
    rw [Quad.lovOn_zero, add_zero]
    unfold relu
    rw [max_eq_right (by linarith), max_eq_right hβ.le]
  · obtain ⟨φ, hφ⟩ := exists_lov_hinge hab s
    exact ⟨φ, Eventually.of_forall fun z => by
      rw [add_zero, ← hφ]; simp [relu]⟩
  · refine ⟨linQ (s • (Pi.single a 1 - Pi.single b 1)), ?_⟩
    filter_upwards [continuousAt_const.eventually_lt hu.continuousAt (by rw [hu0]; linarith :
      -β < (fun z : Fin d → ℝ => s * (z a - z b)) 0)] with z hz
    rw [lovOn_linQ, braid_dot]
    unfold relu
    rw [max_eq_left (by linarith), max_eq_left hβ.le]
    ring

/-! ### Braid networks -/

/-- A two-hidden-layer network with affine skip connections from the input into every
second-layer neuron (`L`) and into the output (`l`), and from the first hidden layer into the
output (`s`) (paper, Definition 6.1). -/
noncomputable def braidEval {w1 w2 : ℕ} (A : Matrix (Fin w1) (Fin d) ℝ) (a : Fin w1 → ℝ)
    (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ) (L : Matrix (Fin w2) (Fin d) ℝ)
    (c : Fin w2 → ℝ) (c0 : ℝ) (s : Fin w1 → ℝ) (l : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  c0 + ∑ k, c k * relu (b k + ∑ j, B k j * relu (A j ⬝ᵥ x + a j) + L k ⬝ᵥ x) +
    (∑ j, s j * relu (A j ⬝ᵥ x + a j) + l ⬝ᵥ x)

lemma maxOn_univ [NeZero d] (x : Fin d → ℝ) : maxOn univ x = maxd x := by
  rw [maxOn, dite_eq_left_of_eq_true (eq_true univ_nonempty)]
  rfl

/-- **Germ of a braid network** (paper, Lemma 6.5, Steps 1 and 2). -/
theorem identity_of_braid [NeZero d] {w1 w2 : ℕ} (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ)
    (L : Matrix (Fin w2) (Fin d) ℝ) (c : Fin w2 → ℝ) (c0 : ℝ) (s : Fin w1 → ℝ) (l : Fin d → ℝ)
    (hA : IsBraid A) (t : ℝ)
    (hloc : ∀ᶠ x in 𝓝 (fun _ : Fin d => t), braidEval A a B b L c c0 s l x = maxd x) :
    ∃ g : Fin w2 → Quad d, Identity univ (univ.filter fun k =>
      b k + ∑ j, B k j * relu (A j ⬝ᵥ (fun _ => t) + a j) + L k ⬝ᵥ (fun _ => t) = 0) c g := by
  set q : Fin d → ℝ := fun _ => t with hq
  set pre : Fin w2 → (Fin d → ℝ) → ℝ :=
    fun k x => b k + ∑ j, B k j * relu (A j ⬝ᵥ x + a j) + L k ⬝ᵥ x with hpre_def
  choose ea eb hne ts hts using hA
  choose gφ eφ using fun j => braid_hinge_germ (hne j) (ts j) (a j) t
  have hAq : ∀ j, A j ⬝ᵥ q = 0 := fun j => by rw [hts j, braid_dot]; simp [hq]
  have eφ' : ∀ᶠ z in 𝓝 (0 : Fin d → ℝ), ∀ j,
      relu (A j ⬝ᵥ (q + z) + a j) = relu (A j ⬝ᵥ q + a j) + (gφ j).lovOn univ z :=
    Filter.eventually_all.mpr fun j => (eφ j).mono fun z hz => by
      rw [hAq j, zero_add, hts j]; exact hz
  set gΓ : Fin w2 → Quad d := fun k => ∑ j, B k j • gφ j + linQ (L k)
  set gΨ : Quad d := ∑ j, s j • gφ j + linQ l
  have hΓ : ∀ k z, (gΓ k).lovOn univ z = ∑ j, B k j * (gφ j).lovOn univ z + L k ⬝ᵥ z :=
    fun k z => by simp only [gΓ, Quad.lovOn_add, Quad.lovOn_sum, lovOn_linQ]
  have hΨ : ∀ z, gΨ.lovOn univ z = ∑ j, s j * (gφ j).lovOn univ z + l ⬝ᵥ z :=
    fun z => by simp only [gΨ, Quad.lovOn_add, Quad.lovOn_sum, lovOn_linQ]
  set P := univ.filter fun k => 0 < pre k q
  set Z := univ.filter fun k => pre k q = 0
  set G : Quad d := ∑ k ∈ P, c k • gΓ k + gΨ
  refine ⟨gΓ, G, fun x => ?_⟩
  rw [maxOn_univ]
  set F : (Fin d → ℝ) → ℝ := fun z =>
    G.lovOn univ z + ∑ k ∈ Z, c k * relu ((gΓ k).lovOn univ z) with hFdef
  suffices h : maxd = F from congrFun h x
  have hF : PosHomog F := by
    intro r hr z
    simp only [hFdef, mul_add, Finset.mul_sum]
    rw [Quad.lovOn_posHomog G univ r hr]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Quad.lovOn_posHomog (gΓ k) univ r hr, relu_mul_of_nonneg hr]; ring
  apply PosHomog.eq_of_eventuallyEq maxd_posHomog hF
  have hq0 : braidEval A a B b L c c0 s l q = t := by
    rw [hloc.self_of_nhds]; exact maxd_const t
  have hshift : Tendsto (fun z : Fin d → ℝ => q + z) (𝓝 0) (𝓝 q) :=
    (continuous_const.add continuous_id).tendsto' 0 q (add_zero q)
  have ev_sign : ∀ᶠ z in 𝓝 (0 : Fin d → ℝ), ∀ k,
      (0 < pre k q → 0 < pre k q + (gΓ k).lovOn univ z) ∧
        (pre k q < 0 → pre k q + (gΓ k).lovOn univ z < 0) := by
    refine Filter.eventually_all.mpr fun k => ?_
    have hc : ContinuousAt (fun z => pre k q + (gΓ k).lovOn univ z) 0 :=
      (continuous_const.add (Quad.continuous_lovOn _ _)).continuousAt
    have h0 : pre k q + (gΓ k).lovOn univ 0 = pre k q := by rw [Quad.lovOn_zero_pt, add_zero]
    refine Filter.Eventually.and ?_ ?_
    · rcases lt_or_ge 0 (pre k q) with hp | hp
      · filter_upwards [continuousAt_const.eventually_lt hc (by rw [h0]; exact hp)] with z hz
        exact fun _ => hz
      · exact Eventually.of_forall fun z h => absurd h (not_lt.mpr hp)
    · rcases lt_or_ge (pre k q) 0 with hp | hp
      · filter_upwards [hc.eventually_lt continuousAt_const (by rw [h0]; exact hp)] with z hz
        exact fun _ => hz
      · exact Eventually.of_forall fun z h => absurd h (not_lt.mpr hp)
  filter_upwards [hshift.eventually hloc, ev_sign, eφ'] with z h1 h2 h3
  have hmax : maxd (q + z) = maxd z + t := by rw [add_comm, hq, maxd_add_const]
  have hpre : ∀ k, pre k (q + z) = pre k q + (gΓ k).lovOn univ z := by
    intro k
    simp only [hpre_def, hΓ]
    simp only [h3]
    rw [dotProduct_add]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hterm : ∀ k, c k * relu (pre k (q + z)) = c k * relu (pre k q) +
      ((if 0 < pre k q then c k * (gΓ k).lovOn univ z else 0) +
        (if pre k q = 0 then c k * relu ((gΓ k).lovOn univ z) else 0)) := by
    intro k
    rw [hpre k]
    rcases lt_trichotomy (pre k q) 0 with hn | h0 | hp
    · simp only [not_lt.mpr hn.le, hn.ne, ite_false, relu_of_neg ((h2 k).2 hn), relu_of_neg hn]
      ring
    · simp only [h0, lt_irrefl, ite_false, ite_true, zero_add, relu_zero]; ring
    · simp only [hp, hp.ne', ite_true, ite_false, relu_of_pos ((h2 k).1 hp), relu_of_pos hp]
      ring
  have hskip : ∑ j, s j * relu (A j ⬝ᵥ (q + z) + a j) + l ⬝ᵥ (q + z) =
      (∑ j, s j * relu (A j ⬝ᵥ q + a j) + l ⬝ᵥ q) + gΨ.lovOn univ z := by
    simp only [hΨ]
    simp only [h3]
    rw [dotProduct_add]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hsum : ∑ k, c k * relu (pre k (q + z)) = ∑ k, c k * relu (pre k q) +
      (∑ k ∈ P, c k * (gΓ k).lovOn univ z + ∑ k ∈ Z, c k * relu ((gΓ k).lovOn univ z)) := by
    simp only [P, Z, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hG : G.lovOn univ z = ∑ k ∈ P, c k * (gΓ k).lovOn univ z + gΨ.lovOn univ z := by
    simp only [G, Quad.lovOn_add, Quad.lovOn_sum]
  have hN : braidEval A a B b L c c0 s l (q + z) = braidEval A a B b L c c0 s l q + F z := by
    simp only [braidEval] at hsum ⊢
    simp only [hpre_def] at hsum
    rw [hsum, hskip, hFdef]
    simp only
    rw [hG]
    ring
  rw [hmax, hN, hq0] at h1
  linarith

/-- **Paper, Theorem 6.2.** A braid network with affine skip connections that computes `max_d`
exactly on an open set containing a diagonal point has `d (d - 1) ≤ 16720 w₂`. -/
theorem braid_width [NeZero d] (hd : 5 ≤ d) {w1 w2 : ℕ} (A : Matrix (Fin w1) (Fin d) ℝ)
    (a : Fin w1 → ℝ) (B : Matrix (Fin w2) (Fin w1) ℝ) (b : Fin w2 → ℝ)
    (L : Matrix (Fin w2) (Fin d) ℝ) (c : Fin w2 → ℝ) (c0 : ℝ) (s : Fin w1 → ℝ) (l : Fin d → ℝ)
    (hA : IsBraid A) {U : Set (Fin d → ℝ)} (hU : IsOpen U) {t : ℝ} (ht : (fun _ => t) ∈ U)
    (hN : ∀ x ∈ U, braidEval A a B b L c c0 s l x = maxd x) :
    d * (d - 1) ≤ 16720 * w2 := by
  have hloc : ∀ᶠ x in 𝓝 (fun _ : Fin d => t), braidEval A a B b L c c0 s l x = maxd x :=
    Filter.eventually_of_mem (hU.mem_nhds ht) hN
  obtain ⟨g, hid⟩ := identity_of_braid A a B b L c c0 s l hA t hloc
  have hid' := identity_restrict subset_rfl univ_nonempty hid
  have h1 := card_bound_of_identity hd hid' fun k hk => (mem_filter.mp hk).2
  have h2 : (((univ : Finset (Fin w2)).filter fun k =>
      b k + ∑ j, B k j * relu (A j ⬝ᵥ (fun _ => t) + a j) + L k ⬝ᵥ (fun _ => t) = 0).filter
        fun k => (g k).eval univ = 0).card ≤ w2 := by
    calc _ ≤ (univ : Finset (Fin w2)).card := card_le_card (by intro k _; exact mem_univ k)
      _ = w2 := by rw [card_univ, Fintype.card_fin]
  calc d * (d - 1) ≤ 16720 * _ := h1
    _ ≤ 16720 * w2 := Nat.mul_le_mul_left _ h2

end ReluMax.Braid

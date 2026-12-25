module

public import ReluMax.Basic

@[expose] public section

/-!
# Representations with absolute values

`AbsRep f m` says `f = h + ∑_{k ∈ s} c k * |g k|` with `h, g k ∈ R1` and `#s ≤ m`,
i.e. `μ(f) ≤ m` in the notation of the paper. `AbsRepH` is the same with `R1h`.

Main facts:
* `absRep_germ`: near a point `q`, only the terms with `g k q = 0` keep an absolute value;
* `absRepH_of_germ`: a germ identity at `q`, pulled back by a linear map, gives a homogeneous
  representation with `#{k ∈ s | g k q = 0}` terms;
* `AbsRep.absRepH`: homogenization.
-/

open Finset Filter Topology Matrix

namespace ReluMax

variable {n r : ℕ}

/-- `μ(f) ≤ m`: `f = h + ∑_{k ∈ s} c k * |g k|` with `h, g k ∈ R1 n` and `#s ≤ m`. -/
def AbsRep (f : (Fin n → ℝ) → ℝ) (m : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → (Fin n → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ),
    s.card ≤ m ∧ h ∈ R1 n ∧ (∀ k, g k ∈ R1 n) ∧ ∀ x, f x = h x + ∑ k ∈ s, c k * |g k x|

/-- Homogeneous version of `AbsRep`. -/
def AbsRepH (f : (Fin n → ℝ) → ℝ) (m : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → (Fin n → ℝ) → ℝ) (h : (Fin n → ℝ) → ℝ),
    s.card ≤ m ∧ h ∈ R1h n ∧ (∀ k, g k ∈ R1h n) ∧ ∀ x, f x = h x + ∑ k ∈ s, c k * |g k x|

lemma AbsRepH.absRep {f : (Fin n → ℝ) → ℝ} {m : ℕ} (hf : AbsRepH f m) : AbsRep f m := by
  obtain ⟨s, c, g, h, hs, hh, hg, e⟩ := hf
  exact ⟨s, c, g, h, hs, R1h_le_R1 hh, fun k => R1h_le_R1 (hg k), e⟩

lemma AbsRep.mono {f : (Fin n → ℝ) → ℝ} {m m' : ℕ} (hf : AbsRep f m) (hm : m ≤ m') :
    AbsRep f m' := by
  obtain ⟨s, c, g, h, hs, hh, hg, e⟩ := hf
  exact ⟨s, c, g, h, hs.trans hm, hh, hg, e⟩

/-- The model expression `H + ∑ c k |G k|` with `H, G k ∈ R1h` is positively homogeneous. -/
lemma posHomog_expr {H : (Fin n → ℝ) → ℝ} (hH : H ∈ R1h n) {G : ℕ → (Fin n → ℝ) → ℝ}
    (hG : ∀ k, G k ∈ R1h n) (K : Finset ℕ) (c : ℕ → ℝ) :
    PosHomog fun z => H z + ∑ k ∈ K, c k * |G k z| := by
  intro t ht z
  simp only
  rw [R1h_posHomog hH t ht, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [R1h_posHomog (hG k) t ht, abs_mul, abs_of_nonneg ht]
  ring

/-- **Germ of a representation.** Near `q`, the terms with `g k q ≠ 0` lose their absolute
value and are absorbed into the homogeneous part. -/
lemma absRep_germ {f : (Fin n → ℝ) → ℝ} {s : Finset ℕ} {c : ℕ → ℝ}
    {g : ℕ → (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → ℝ} (hh : h ∈ R1 n) (hg : ∀ k, g k ∈ R1 n)
    (e : ∀ x, f x = h x + ∑ k ∈ s, c k * |g k x|) (q : Fin n → ℝ) :
    ∃ H ∈ R1h n, ∃ G : ℕ → (Fin n → ℝ) → ℝ, (∀ k, G k ∈ R1h n) ∧
      ∀ᶠ z in 𝓝 (0 : Fin n → ℝ),
        f (q + z) = f q + (H z + ∑ k ∈ s.filter (fun k => g k q = 0), c k * |G k z|) := by
  obtain ⟨Hh, hHh, eh⟩ := R1_germ hh q
  choose G hG eG using fun k => R1_germ (hg k) q
  set K := s.filter (fun k => g k q = 0) with hK
  set J := s.filter (fun k => ¬ g k q = 0) with hJ
  let sg : ℕ → ℝ := fun k => if 0 < g k q then 1 else -1
  let H : (Fin n → ℝ) → ℝ := Hh + ∑ k ∈ J, (c k * sg k) • G k
  have hH : H ∈ R1h n :=
    (R1h n).add_mem hHh ((R1h n).sum_mem fun k _ => (R1h n).smul_mem _ (hG k))
  have Hz : ∀ z, H z = Hh z + ∑ k ∈ J, c k * sg k * G k z := by
    intro z; simp [H, Finset.sum_apply]
  have ev1 : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ), ∀ k ∈ s, g k (q + z) = g k q + G k z :=
    (Filter.eventually_all_finset s).mpr fun k _ => eG k
  have ev2 : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ), ∀ k ∈ J, |G k z| < |g k q| := by
    refine (Filter.eventually_all_finset J).mpr fun k hk => ?_
    have hk' : g k q ≠ 0 := (Finset.mem_filter.mp hk).2
    have hc : ContinuousAt (fun z => |G k z|) 0 := (R1h_continuous (hG k)).abs.continuousAt
    have h0 : |G k 0| < |g k q| := by
      rw [R1h_map_zero (hG k), abs_zero]; exact abs_pos.mpr hk'
    exact hc.eventually_lt continuousAt_const h0
  refine ⟨H, hH, G, hG, ?_⟩
  filter_upwards [ev1, ev2, eh] with z h1 h2 h3
  have S1 := Finset.sum_filter_add_sum_filter_not s (fun k => g k q = 0)
    (fun k => c k * |g k (q + z)|)
  have S2 := Finset.sum_filter_add_sum_filter_not s (fun k => g k q = 0)
    (fun k => c k * |g k q|)
  have eK : ∑ k ∈ K, c k * |g k (q + z)| = ∑ k ∈ K, c k * |G k z| := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hks, hk0⟩ := Finset.mem_filter.mp hk
    rw [h1 k hks, hk0, zero_add]
  have eK0 : ∑ k ∈ K, c k * |g k q| = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2, abs_zero, mul_zero]
  have eJ : ∑ k ∈ J, c k * |g k (q + z)| =
      ∑ k ∈ J, c k * |g k q| + ∑ k ∈ J, c k * sg k * G k z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hks, hk0⟩ := Finset.mem_filter.mp hk
    have hlt := abs_lt.mp (h2 k hk)
    rw [h1 k hks]
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have hsg : sg k = -1 := by simp [sg, not_lt.mpr hneg.le]
      rw [abs_of_neg hneg] at hlt
      rw [hsg, abs_of_neg hneg, abs_of_neg (by linarith [hlt.2])]
      ring
    · have hsg : sg k = 1 := by simp [sg, hpos]
      rw [abs_of_pos hpos] at hlt
      rw [hsg, abs_of_pos hpos, abs_of_pos (by linarith [hlt.1])]
      ring
  rw [e (q + z), e q, h3, Hz, ← S1, ← S2, eK, eK0, eJ]
  ring

/-- A germ identity `f (q + M w) = f q + F w` near `w = 0`, with `F` positively homogeneous,
gives a homogeneous representation of `F` using only the terms with `g k q = 0`. -/
lemma absRepH_of_germ {f : (Fin n → ℝ) → ℝ} {s : Finset ℕ} {c : ℕ → ℝ}
    {g : ℕ → (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → ℝ} (hh : h ∈ R1 n) (hg : ∀ k, g k ∈ R1 n)
    (e : ∀ x, f x = h x + ∑ k ∈ s, c k * |g k x|) (q : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) {F : (Fin r → ℝ) → ℝ} (hF : PosHomog F)
    (hloc : ∀ᶠ w in 𝓝 (0 : Fin r → ℝ), f (q + M *ᵥ w) = f q + F w) :
    AbsRepH F (s.filter (fun k => g k q = 0)).card := by
  obtain ⟨H, hH, G, hG, ev⟩ := absRep_germ hh hg e q
  have hM : Tendsto (fun w : Fin r → ℝ => M *ᵥ w) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun w : Fin r → ℝ => M *ᵥ w :=
      Continuous.matrix_mulVec continuous_const continuous_id
    simpa using hc.tendsto 0
  have hH' := R1h_comp_linear hH M
  have hG' := fun k => R1h_comp_linear (hG k) M
  have key : F = fun w => (fun y => H (M *ᵥ y)) w +
      ∑ k ∈ s.filter (fun k => g k q = 0), c k * |(fun y => G k (M *ᵥ y)) w| := by
    apply PosHomog.eq_of_eventuallyEq hF (posHomog_expr hH' hG' _ c)
    filter_upwards [hM.eventually ev, hloc] with w h1 h2
    show F w = H (M *ᵥ w) + ∑ k ∈ s.filter (fun k => g k q = 0), c k * |G k (M *ᵥ w)|
    linarith
  exact ⟨_, c, fun k y => G k (M *ᵥ y), fun y => H (M *ᵥ y), le_rfl, hH', hG',
    fun x => congrFun key x⟩

/-- **Homogenization.** A positively homogeneous function with `μ ≤ m` has a homogeneous
representation with at most `m` terms. -/
lemma AbsRep.absRepH {f : (Fin n → ℝ) → ℝ} {m : ℕ} (hf : AbsRep f m) (hhom : PosHomog f) :
    AbsRepH f m := by
  obtain ⟨s, c, g, h, hs, hh, hg, e⟩ := hf
  have f0 : f 0 = 0 := by simpa using hhom 0 le_rfl 0
  have := absRepH_of_germ hh hg e 0 (1 : Matrix (Fin n) (Fin n) ℝ) hhom
    (Eventually.of_forall fun w => by simp [f0])
  obtain ⟨s', c', g', h', hs', hh', hg', e'⟩ := this
  exact ⟨s', c', g', h', hs'.trans ((Finset.card_filter_le _ _).trans hs), hh', hg', e'⟩

end ReluMax

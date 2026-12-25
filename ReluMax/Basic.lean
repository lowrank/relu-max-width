module

public import Mathlib

@[expose] public section

/-!
# One-hidden-layer ReLU functions

`R1 n` is the space of one-hidden-layer ReLU functions on `ℝⁿ` (all biases allowed), and
`R1h n` the homogeneous ones (no biases). We prove the facts used in the paper:
* `R1h` functions are positively homogeneous and continuous;
* **parity**: the odd part `Φ z - Φ (-z)` of an `R1h` function is linear;
* germs: near any point `q`, an `R1` function is `φ q + Φ (z)` with `Φ ∈ R1h`;
* closure under composition with affine maps.
-/

open Finset Filter Topology Matrix

namespace ReluMax

/-- The ReLU activation. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

lemma relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  unfold relu
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

lemma relu_add_relu_neg (t : ℝ) : relu t + relu (-t) = |t| := by
  unfold relu
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring

lemma relu_eq_half (t : ℝ) : relu t = t / 2 + |t| / 2 := by
  have h1 := relu_sub_relu_neg t
  have h2 := relu_add_relu_neg t
  linarith

lemma relu_mul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (a : ℝ) : relu (t * a) = t * relu a := by
  unfold relu
  rw [mul_max_of_nonneg _ _ ht, mul_zero]

lemma relu_of_pos {t : ℝ} (ht : 0 < t) : relu t = t := max_eq_left ht.le

lemma relu_of_neg {t : ℝ} (ht : t < 0) : relu t = 0 := max_eq_right ht.le

lemma relu_zero : relu 0 = 0 := by simp [relu]

lemma continuous_relu : Continuous relu := continuous_id.max continuous_const

variable {n r : ℕ}

/-- One-hidden-layer ReLU functions on `ℝⁿ`: the span of the ridge functions
`x ↦ relu (u ⬝ᵥ x + b)`. Constants and linear functions belong to it. -/
def R1 (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun p : (Fin n → ℝ) × ℝ => fun x => relu (p.1 ⬝ᵥ x + p.2))

/-- Homogeneous one-hidden-layer ReLU functions: the span of `x ↦ relu (u ⬝ᵥ x)`. -/
def R1h (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun u : Fin n → ℝ => fun x => relu (u ⬝ᵥ x))

lemma ridge_mem_R1 (u : Fin n → ℝ) (b : ℝ) : (fun x => relu (u ⬝ᵥ x + b)) ∈ R1 n :=
  Submodule.subset_span ⟨(u, b), rfl⟩

lemma ridge_mem_R1h (u : Fin n → ℝ) : (fun x => relu (u ⬝ᵥ x)) ∈ R1h n :=
  Submodule.subset_span ⟨u, rfl⟩

lemma R1h_le_R1 : R1h n ≤ R1 n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  simpa using ridge_mem_R1 u 0

lemma const_mem_R1 (a : ℝ) : (fun _ => a) ∈ R1 n := by
  have h := Submodule.smul_mem (R1 n) a (ridge_mem_R1 (0 : Fin n → ℝ) 1)
  convert h using 1
  funext x
  simp [relu]

lemma linear_mem_R1h (w : Fin n → ℝ) : (fun x => w ⬝ᵥ x) ∈ R1h n := by
  have h := Submodule.sub_mem (R1h n) (ridge_mem_R1h w) (ridge_mem_R1h (-w))
  convert h using 1
  funext x
  simp [neg_dotProduct, relu_sub_relu_neg]

lemma abs_linear_mem_R1h (w : Fin n → ℝ) : (fun x => |w ⬝ᵥ x|) ∈ R1h n := by
  have h := Submodule.add_mem (R1h n) (ridge_mem_R1h w) (ridge_mem_R1h (-w))
  convert h using 1
  funext x
  simp [neg_dotProduct, relu_add_relu_neg]

/-- Positive homogeneity of degree one. -/
def PosHomog (F : (Fin n → ℝ) → ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → ∀ z, F (t • z) = t * F z

lemma R1h_posHomog {Φ : (Fin n → ℝ) → ℝ} (hΦ : Φ ∈ R1h n) : PosHomog Φ := by
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    intro t ht z
    simp only [dotProduct_smul, smul_eq_mul]
    exact relu_mul_of_nonneg ht _
  | zero => intro t _ z; simp
  | add x y _ _ hx hy =>
    intro t ht z; simp only [Pi.add_apply]; rw [hx t ht, hy t ht]; ring
  | smul a x _ hx =>
    intro t ht z; simp only [Pi.smul_apply, smul_eq_mul]; rw [hx t ht]; ring

lemma R1h_map_zero {Φ : (Fin n → ℝ) → ℝ} (hΦ : Φ ∈ R1h n) : Φ 0 = 0 := by
  have := R1h_posHomog hΦ 0 le_rfl 0
  simpa using this

/-- **Parity.** The odd part of a homogeneous one-hidden-layer function is linear. -/
lemma R1h_parity {Φ : (Fin n → ℝ) → ℝ} (hΦ : Φ ∈ R1h n) :
    ∃ w : Fin n → ℝ, ∀ z, Φ z - Φ (-z) = w ⬝ᵥ z := by
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨u, fun z => by simp [dotProduct_neg, relu_sub_relu_neg]⟩
  | zero => exact ⟨0, fun z => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w₁, h₁⟩ := hx
    obtain ⟨w₂, h₂⟩ := hy
    exact ⟨w₁ + w₂, fun z => by simp only [Pi.add_apply, add_dotProduct]; linarith [h₁ z, h₂ z]⟩
  | smul a x _ hx =>
    obtain ⟨w, h⟩ := hx
    exact ⟨a • w, fun z => by
      simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct]; rw [← h z]; ring⟩

lemma R1_continuous {φ : (Fin n → ℝ) → ℝ} (hφ : φ ∈ R1 n) : Continuous φ := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact continuous_relu.comp ((continuous_const.dotProduct continuous_id).add continuous_const)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact continuous_const.mul hx

lemma R1h_continuous {Φ : (Fin n → ℝ) → ℝ} (hΦ : Φ ∈ R1h n) : Continuous Φ :=
  R1_continuous (R1h_le_R1 hΦ)

/-- Composition with an affine map `y ↦ p + M *ᵥ y` preserves `R1`. -/
lemma R1_comp_affine {φ : (Fin n → ℝ) → ℝ} (hφ : φ ∈ R1 n) (M : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) : (fun y => φ (p + M *ᵥ y)) ∈ R1 r := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u, b⟩, rfl⟩ := hx
    have h := ridge_mem_R1 (u ᵥ* M) (u ⬝ᵥ p + b)
    convert h using 1
    funext y
    simp only [dotProduct_add, dotProduct_mulVec]
    ring_nf
  | zero => exact (R1 r).zero_mem
  | add x y _ _ hx hy => exact (R1 r).add_mem hx hy
  | smul a x _ hx => exact (R1 r).smul_mem a hx

/-- Composition with a linear map `y ↦ M *ᵥ y` preserves `R1h`. -/
lemma R1h_comp_linear {Φ : (Fin n → ℝ) → ℝ} (hΦ : Φ ∈ R1h n) (M : Matrix (Fin n) (Fin r) ℝ) :
    (fun y => Φ (M *ᵥ y)) ∈ R1h r := by
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    have h := ridge_mem_R1h (u ᵥ* M)
    convert h using 1
    funext y
    simp only [dotProduct_mulVec]
  | zero => exact (R1h r).zero_mem
  | add x y _ _ hx hy => exact (R1h r).add_mem hx hy
  | smul a x _ hx => exact (R1h r).smul_mem a hx

/-- **Germs.** Near any point `q`, a one-hidden-layer function equals `φ q + Φ z`,
with `Φ` homogeneous. -/
lemma R1_germ {φ : (Fin n → ℝ) → ℝ} (hφ : φ ∈ R1 n) (q : Fin n → ℝ) :
    ∃ Φ ∈ R1h n, ∀ᶠ z in 𝓝 (0 : Fin n → ℝ), φ (q + z) = φ q + Φ z := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u, b⟩, rfl⟩ := hx
    set a := u ⬝ᵥ q + b with ha
    have hcont : Continuous fun z : Fin n → ℝ => u ⬝ᵥ z + a :=
      (continuous_const.dotProduct continuous_id).add continuous_const
    rcases lt_trichotomy a 0 with hneg | hzero | hpos
    · refine ⟨0, (R1h n).zero_mem, ?_⟩
      have : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ), u ⬝ᵥ z + a < 0 :=
        hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hneg)
      filter_upwards [this] with z hz
      have e : u ⬝ᵥ (q + z) + b = u ⬝ᵥ z + a := by rw [dotProduct_add, ha]; ring
      show relu (u ⬝ᵥ (q + z) + b) = relu (u ⬝ᵥ q + b) + 0
      rw [e, ← ha, relu_of_neg hz, relu_of_neg hneg, add_zero]
    · refine ⟨fun z => relu (u ⬝ᵥ z), ridge_mem_R1h u, Eventually.of_forall fun z => ?_⟩
      have e : u ⬝ᵥ (q + z) + b = u ⬝ᵥ z + a := by rw [dotProduct_add, ha]; ring
      show relu (u ⬝ᵥ (q + z) + b) = relu (u ⬝ᵥ q + b) + relu (u ⬝ᵥ z)
      rw [e, ← ha, hzero, add_zero, relu_zero, zero_add]
    · refine ⟨fun z => u ⬝ᵥ z, linear_mem_R1h u, ?_⟩
      have : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ), 0 < u ⬝ᵥ z + a :=
        continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hpos)
      filter_upwards [this] with z hz
      have e : u ⬝ᵥ (q + z) + b = u ⬝ᵥ z + a := by rw [dotProduct_add, ha]; ring
      show relu (u ⬝ᵥ (q + z) + b) = relu (u ⬝ᵥ q + b) + u ⬝ᵥ z
      rw [e, ← ha, relu_of_pos hz, relu_of_pos hpos]
      ring
  | zero => exact ⟨0, (R1h n).zero_mem, Eventually.of_forall fun z => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Φ₁, h₁, e₁⟩ := hx
    obtain ⟨Φ₂, h₂, e₂⟩ := hy
    refine ⟨Φ₁ + Φ₂, (R1h n).add_mem h₁ h₂, ?_⟩
    filter_upwards [e₁, e₂] with z hz₁ hz₂
    simp only [Pi.add_apply]; rw [hz₁, hz₂]; ring
  | smul a x _ hx =>
    obtain ⟨Φ, h, e⟩ := hx
    refine ⟨a • Φ, (R1h n).smul_mem a h, ?_⟩
    filter_upwards [e] with z hz
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hz]; ring

/-- Two positively homogeneous functions that agree near `0` agree everywhere. -/
lemma PosHomog.eq_of_eventuallyEq {F G : (Fin n → ℝ) → ℝ} (hF : PosHomog F) (hG : PosHomog G)
    (h : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ), F z = G z) : F = G := by
  funext z
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 ((0 : ℝ) • z)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htFG, htpos⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hpos : (0 : ℝ) < t := htpos
  have := htFG
  rw [hF t hpos.le, hG t hpos.le] at this
  exact mul_left_cancel₀ hpos.ne' this

end ReluMax

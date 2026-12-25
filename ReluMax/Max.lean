module

public import ReluMax.AbsRep

@[expose] public section

/-!
# The maximum function

`maxd x = max_i x i` on `Fin d → ℝ` (for `d ≠ 0`), basic properties, coordinate-selection
matrices, and **Lemma Y′**: no one-hidden-layer function agrees with `max₃` near `0`.
The proof of Lemma Y′ uses only germs and parity.
-/

open Finset Filter Topology Matrix

namespace ReluMax

section maxd

variable {d : ℕ} [NeZero d]

lemma univ_nonempty_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨0, Finset.mem_univ _⟩

/-- `max_d(x) = max {x₀, …, x_{d-1}}`. -/
noncomputable def maxd (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' univ_nonempty_fin x

lemma le_maxd (x : Fin d → ℝ) (i : Fin d) : x i ≤ maxd x :=
  Finset.le_sup' x (Finset.mem_univ i)

lemma maxd_le_iff {x : Fin d → ℝ} {a : ℝ} : maxd x ≤ a ↔ ∀ i, x i ≤ a := by
  unfold maxd
  rw [Finset.sup'_le_iff]
  simp

lemma exists_eq_maxd (x : Fin d → ℝ) : ∃ i, x i = maxd x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty_fin x
  exact ⟨i, hi.symm⟩

lemma maxd_eq_of {x : Fin d → ℝ} {a : ℝ} (h1 : ∀ i, x i ≤ a) (h2 : ∃ i, x i = a) :
    maxd x = a := by
  refine le_antisymm (maxd_le_iff.mpr h1) ?_
  obtain ⟨i, hi⟩ := h2
  rw [← hi]
  exact le_maxd x i

lemma maxd_posHomog : PosHomog (maxd (d := d)) := by
  intro t ht z
  apply maxd_eq_of
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_maxd z i) ht
  · obtain ⟨i, hi⟩ := exists_eq_maxd z
    exact ⟨i, by simp [hi]⟩

lemma maxd_zero : maxd (0 : Fin d → ℝ) = 0 := by
  simpa using maxd_posHomog 0 le_rfl (0 : Fin d → ℝ)

lemma maxd_add_const (x : Fin d → ℝ) (t : ℝ) : maxd (x + fun _ => t) = maxd x + t := by
  apply maxd_eq_of
  · intro i
    simp only [Pi.add_apply]
    linarith [le_maxd x i]
  · obtain ⟨i, hi⟩ := exists_eq_maxd x
    exact ⟨i, by simp [hi]⟩

lemma maxd_const (t : ℝ) : maxd (fun _ : Fin d => t) = t :=
  maxd_eq_of (fun _ => le_rfl) ⟨0, rfl⟩

end maxd

section selMat

variable {n r : ℕ}

/-- The matrix whose row `i` copies coordinate `τ i` of the input (or is zero if `τ i = none`). -/
def selMat (τ : Fin n → Option (Fin r)) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j => if τ i = some j then 1 else 0

lemma selMat_mulVec (τ : Fin n → Option (Fin r)) (y : Fin r → ℝ) (i : Fin n) :
    (selMat τ *ᵥ y) i = (τ i).elim 0 y := by
  simp only [selMat, mulVec, dotProduct, Matrix.of_apply]
  cases h : τ i with
  | none => simp
  | some j =>
    simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, Option.elim_some]
    rw [Finset.sum_ite_eq]
    simp

end selMat

/-- **Lemma Y′.** No one-hidden-layer function on `ℝ³` agrees with `max₃` near `0`. -/
theorem not_R1_near_zero_max3 {φ : (Fin 3 → ℝ) → ℝ} (hφ : φ ∈ R1 3)
    (h : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), φ y = maxd y) : False := by
  obtain ⟨Φ, hΦ, eΦ⟩ := R1_germ hφ 0
  have φ0 : φ 0 = 0 := by rw [h.self_of_nhds, maxd_zero]
  have hloc : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℝ), Φ z = maxd z := by
    filter_upwards [eΦ, h] with z h1 h2
    rw [zero_add, φ0, zero_add] at h1
    rw [← h1, h2]
  have hglob : Φ = maxd := PosHomog.eq_of_eventuallyEq (R1h_posHomog hΦ) maxd_posHomog hloc
  obtain ⟨w, hw⟩ := R1h_parity hΦ
  rw [hglob] at hw
  have v1 : maxd (![1, 0, 0] : Fin 3 → ℝ) = 1 :=
    maxd_eq_of (fun i => by fin_cases i <;> simp) ⟨0, by simp⟩
  have v2 : maxd (![0, 1, 0] : Fin 3 → ℝ) = 1 :=
    maxd_eq_of (fun i => by fin_cases i <;> simp) ⟨1, by simp⟩
  have v3 : maxd (![1, 1, 0] : Fin 3 → ℝ) = 1 :=
    maxd_eq_of (fun i => by fin_cases i <;> simp) ⟨0, by simp⟩
  have u1 : maxd (-![1, 0, 0] : Fin 3 → ℝ) = 0 :=
    maxd_eq_of (fun i => by fin_cases i <;> simp) ⟨1, by simp⟩
  have u2 : maxd (-![0, 1, 0] : Fin 3 → ℝ) = 0 :=
    maxd_eq_of (fun i => by fin_cases i <;> simp) ⟨0, by simp⟩
  have u3 : maxd (-![1, 1, 0] : Fin 3 → ℝ) = 0 :=
    maxd_eq_of (fun i => by fin_cases i <;> simp) ⟨2, by simp⟩
  have e1 := hw ![1, 0, 0]
  have e2 := hw ![0, 1, 0]
  have e3 := hw ![1, 1, 0]
  rw [v1, u1] at e1
  rw [v2, u2] at e2
  rw [v3, u3] at e3
  simp [dotProduct, Fin.sum_univ_three] at e1 e2 e3
  linarith

end ReluMax

module

public import ReluMax.Bounds

@[expose] public section

/-!
# Sanity checks: the definitions are not vacuous

`max₄ = ½ (m₀₁ + m₂₃) + ½ |m₀₁ - m₂₃|` with `m_ij = max (x i) (x j) ∈ R1`, so
`μ(max₄) ≤ 1` and hence `μ(max₃) ≤ 1`. With `mu_max3` this gives `μ(max₃) = μ(max₄) = 1`.
-/

open Finset Matrix

namespace ReluMax

lemma max_eq_half (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

lemma max_pair_mem {n : ℕ} (i j : Fin n) : (fun x : Fin n → ℝ => max (x i) (x j)) ∈ R1 n := by
  have h1 := R1h_le_R1 (linear_mem_R1h (Pi.single j 1 : Fin n → ℝ))
  have h2 := ridge_mem_R1 (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ) 0
  convert (R1 n).add_mem h1 h2 using 1
  funext x
  simp only [Pi.add_apply, sub_dotProduct, single_dotProduct, one_mul, add_zero, relu]
  rcases le_total (x i) (x j) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

/-- `μ(max₄) ≤ 1`. -/
theorem absRep_max4 : AbsRep (maxd (d := 4)) 1 := by
  let m01 : (Fin 4 → ℝ) → ℝ := fun x => max (x 0) (x 1)
  let m23 : (Fin 4 → ℝ) → ℝ := fun x => max (x 2) (x 3)
  refine ⟨{0}, fun _ => 1 / 2, fun _ => m01 - m23, (1 / 2 : ℝ) • (m01 + m23), by simp,
    (R1 4).smul_mem _ ((R1 4).add_mem (max_pair_mem 0 1) (max_pair_mem 2 3)),
    fun _ => (R1 4).sub_mem (max_pair_mem 0 1) (max_pair_mem 2 3), fun x => ?_⟩
  have hx : maxd x = max (m01 x) (m23 x) := by
    apply maxd_eq_of
    · intro i
      fin_cases i <;> simp [m01, m23]
    · rcases max_choice (m01 x) (m23 x) with h | h <;> rw [h]
      · rcases max_choice (x 0) (x 1) with h' | h'
        · exact ⟨0, h'.symm⟩
        · exact ⟨1, h'.symm⟩
      · rcases max_choice (x 2) (x 3) with h' | h'
        · exact ⟨2, h'.symm⟩
        · exact ⟨3, h'.symm⟩
  rw [hx, max_eq_half]
  simp only [Finset.sum_singleton, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- `μ(max₃) ≤ 1`. -/
theorem absRep_max3 : AbsRep (maxd (d := 3)) 1 := absRep_max4.maxd_mono (by norm_num)

/-- `μ(max₃) = 1` and `μ(max₄) = 1`. -/
theorem mu_max3_max4_eq_one :
    AbsRep (maxd (d := 3)) 1 ∧ ¬ AbsRep (maxd (d := 3)) 0 ∧
    AbsRep (maxd (d := 4)) 1 ∧ ¬ AbsRep (maxd (d := 4)) 0 :=
  ⟨absRep_max3, mu_max3, absRep_max4, mu_maxd_ge (by norm_num)⟩

end ReluMax

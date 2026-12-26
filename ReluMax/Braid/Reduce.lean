module

public import ReluMax.Braid.Flag

@[expose] public section

/-!
# Reduction to reflected neurons (paper, Theorem 6.12)

A quadratic `g` with `g(E) = 0` is *reflected* on `E` if at most one `a ∈ E` has
`g(E \ {a}) ≠ 0`, i.e. `g(E \ {a}) = c [a = y]` for some `y`, `c`. If every reflected neuron
survives with probability at most `C/(m(m-1))` on every `m`-set, `m ≥ 6`, and `C ≥ 20`, then every
neuron does (`surv_le_of_reflected`). With the survival probability computed from the top this is
an induction on `|E|`: a neuron with two blocked elements loses a factor `(n-2)/n` at the top step.
-/

open Finset

namespace ReluMax.Braid

variable {d : ℕ}

/-- `h` is reflected on `E` with apex `y` and constant `c`. -/
def Reflected (h : Quad d) (E : Finset (Fin d)) (y : Fin d) (c : ℝ) : Prop :=
  h.eval E = 0 ∧ ∀ a ∈ E, h.eval (E.erase a) = if a = y then c else 0

/-- **Reduction to reflected neurons** (paper, Theorem 6.12). -/
theorem surv_le_of_reflected (C : ℝ) (hC : 20 ≤ C)
    (hrefl : ∀ (E : Finset (Fin d)) (h : Quad d) (y : Fin d) (c : ℝ), 6 ≤ E.card →
      Reflected h E y c → surv h E ≤ C / ((E.card : ℝ) * ((E.card : ℝ) - 1))) :
    ∀ n, 5 ≤ n → ∀ (E : Finset (Fin d)) (g : Quad d), E.card = n →
      surv g E ≤ C / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro E g _
    calc surv g E ≤ 1 := surv_le_one g _ E rfl
      _ ≤ C / (((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1)) := by
        rw [le_div_iff₀ (by norm_num)]; norm_num; linarith
  | succ n hn ih =>
    intro E g hE
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hden : 0 < ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) := by push_cast; nlinarith
    by_cases h0 : g.eval E = 0
    swap
    · rw [surv_of_ne h0]; exact div_nonneg (by linarith) hden.le
    set B := E.filter fun a => g.eval (E.erase a) ≠ 0
    by_cases hB : B.card ≤ 1
    · obtain ⟨y, hy⟩ : ∃ y, ∀ a ∈ B, a = y := by
        by_cases hBne : B.Nonempty
        · obtain ⟨y, hyB⟩ := hBne
          exact ⟨y, fun a ha => Finset.card_le_one.mp hB a ha y hyB⟩
        · obtain ⟨y, -⟩ : E.Nonempty := card_pos.mp (by omega)
          exact ⟨y, fun a ha => absurd ⟨a, ha⟩ hBne⟩
      have hyc : ∀ a ∈ E, g.eval (E.erase a) = if a = y then g.eval (E.erase y) else 0 := by
        intro a ha
        by_cases hay : a = y
        · simp only [hay, ite_true]
        · simp only [hay, ite_false]
          by_contra hne
          exact hay (hy a (mem_filter.mpr ⟨ha, hne⟩))
      have := hrefl E g y _ (by omega) ⟨h0, hyc⟩
      rwa [hE] at this
    · have hB2 : 2 ≤ B.card := by omega
      rw [surv_step h0 (by omega)]
      set A := E.filter fun a => g.eval (E.erase a) = 0
      have hsum : ∑ z ∈ E, surv g (E.erase z) = ∑ z ∈ A, surv g (E.erase z) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h
        · rfl
        · exact surv_of_ne h
      have hAB := Finset.card_filter_add_card_filter_not
        (s := E) (p := fun a => g.eval (E.erase a) = 0)
      have hcardA : A.card + 2 ≤ n + 1 := by
        have h1 : B.card = (E.filter fun a => ¬ g.eval (E.erase a) = 0).card := rfl
        have h2 : A.card = (E.filter fun a => g.eval (E.erase a) = 0).card := rfl
        omega
      have hAr : (A.card : ℝ) ≤ (n : ℝ) - 1 := by
        have : ((A.card + 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcardA
        push_cast at this; linarith
      set D := C / ((n : ℝ) * ((n : ℝ) - 1))
      have hD0 : 0 ≤ D := div_nonneg (by linarith) (by nlinarith)
      have hterm : ∀ z ∈ A, surv g (E.erase z) ≤ D := fun z hz =>
        ih (E.erase z) g (by rw [card_erase_of_mem (mem_filter.mp hz).1, hE]; rfl)
      rw [hsum, hE]
      calc (∑ z ∈ A, surv g (E.erase z)) / ((n + 1 : ℕ) : ℝ)
          ≤ ((A.card : ℝ) * D) / ((n + 1 : ℕ) : ℝ) := by
            gcongr
            calc ∑ z ∈ A, surv g (E.erase z) ≤ ∑ _z ∈ A, D := Finset.sum_le_sum hterm
              _ = A.card * D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((n : ℝ) - 1) * D) / ((n + 1 : ℕ) : ℝ) := by gcongr
        _ = C / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by
            simp only [D]
            have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
            have h2 : (n : ℝ) ≠ 0 := by linarith
            have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
            push_cast
            field_simp
            ring_nf
            field_simp

end ReluMax.Braid

module

public import Zhang113
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open Matrix Finset
namespace Zhang113

variable {n : ℕ}

/-- Conjecture 1.13 of Teng Zhang, arXiv:2603.07423v2, p. 8, with squared row norms. -/
theorem conjecture (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : ∀ i, 1 ≤ ∑ j, A i j ^ 2)
    (h₂ : ∑ i, 1 / (1 + ∑ j, A i j ^ 2) ≤ 1) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i| :=
  forward A (by simpa using hn) h₁ h₂

/-- The same conjecture as printed, with the Euclidean norm of each row. -/
theorem conjecture_norm (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : ∀ i, 1 ≤ ‖WithLp.toLp 2 (A i)‖)
    (h₂ : ∑ i, 1 / (1 + ‖WithLp.toLp 2 (A i)‖ ^ 2) ≤ 1) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i| := by
  have e (i) : ‖WithLp.toLp 2 (A i)‖ ^ 2 = ∑ j, A i j ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  simp only [e] at h₂
  exact conjecture hn A (fun i ↦ by rw [← e]; exact one_le_pow₀ (h₁ i)) h₂

/-- The exact criterion. The two row conditions cannot be weakened for any list of
positive squared row norms. -/
theorem criterion (hn : 2 ≤ n) (R : Fin n → ℝ) (hR : ∀ i, 0 < R i) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, A i j ^ 2 = R i) →
      ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |(A *ᵥ x) i|) ↔
    (∀ i, 1 ≤ R i) ∧ ∑ i, 1 / (1 + R i) ≤ 1 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun h A hA ↦ ?_⟩
  · by_contra! hi
    obtain ⟨A, hA, hn⟩ := short_row R hR i hi
    exact hn (h A hA)
  · by_contra! hs
    obtain ⟨A, hA, hn⟩ := large_sum R hR hs
    exact hn (h A hA)
  · exact conjecture hn A (by simpa only [hA] using h.1) (by simpa only [hA] using h.2)

end Zhang113

module

/- The T(b) argument and the Carleson embedding. informal-proof.md section 6. -/
public import Kato.Carleson.Stop

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace Kato

/-- (S): the dyadic square function bound for `Θ`. -/
theorem square_bound (n : ℕ) (hn : 1 ≤ n) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ C : ℝ≥0, ∀ a : Coeff (L2V n) lam Lam, IsMult a → ∀ x : H1g n,
      ∑' k : ℤ, ‖(sys n).theta a (2 ^ k) ((sys n).D x)‖ₑ ^ 2 ≤ C * ‖(sys n).D x‖ₑ ^ 2 := by
  obtain ⟨Cp, hCp⟩ := principal_part_gamma n hlam hle
  obtain ⟨M, hM, Cs, hT⟩ := R5.exists_isTest n hlam hle Cp
  obtain ⟨C, hC⟩ := R5.embedding_of_tests n hn hM Cs
  refine ⟨2 * Cp + 2 * C, fun a ha x => ?_⟩
  obtain ⟨h1, -, h2⟩ := hCp a ha
  have h3 := hC _ h1 (hT a _ h1 h2) ((sys n).D x)
  set A : ℤ → ℝ≥0∞ := fun k => ∫⁻ y, ‖(sys n).theta a (2 ^ k) ((sys n).D x) y -
    ⟪gamma a k y, avg k ((sys n).D x) y⟫_ℂ‖ₑ ^ 2
  set B : ℤ → ℝ≥0∞ := fun k => ∫⁻ y, ‖⟪gamma a k y, avg k ((sys n).D x) y⟫_ℂ‖ₑ ^ 2
  have h (k : ℤ) : ‖(sys n).theta a (2 ^ k) ((sys n).D x)‖ₑ ^ 2 ≤ 2 * B k + 2 * A k := by
    have m1 : Measurable fun y => ⟪gamma a k y, avg k ((sys n).D x) y⟫_ℂ :=
      continuous_inner.measurable.comp ((h1 k).prodMk (measurable_avg k _))
    simp only [A, B]
    rw [enorm_sq_eq, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_add_left ((m1.eNorm.pow_const 2).const_mul 2)]
    refine lintegral_mono fun y => ?_
    have := R5.sq_two ⟪gamma a k y, avg k ((sys n).D x) y⟫_ℂ
      ((sys n).theta a (2 ^ k) ((sys n).D x) y)
    rwa [eNorm_sub_rev] at this
  calc _ ≤ ∑' k, (2 * B k + 2 * A k) := tsum_le_tsum h
    _ = 2 * ∑' k, B k + 2 * ∑' k, A k := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ 2 * (C * ‖(sys n).D x‖ₑ ^ 2) + 2 * (Cp * ‖(sys n).D x‖ₑ ^ 2) := by gcongr; exact h2 x
    _ = _ := by push_cast; ring

end Kato

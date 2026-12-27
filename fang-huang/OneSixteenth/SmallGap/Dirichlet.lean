module
public import OneSixteenth.SmallGap.Wallis

@[expose] public section


/-! Fact (A) from the classical integral `∫₀^∞ sin² t / t² dt = π/2` (`SinSqIntegral`),
by `1 - cos(tz) = 2 sin²(|z| t/2)` and the substitution `s = |z| t/2`. -/
namespace FangHuang
namespace SG
open Finset MeasureTheory Set Real

/-- **Fact (A₀)**, classical, proved in Integrals/Sin.lean: `∫₀^∞ sin² t / t² dt = π/2`, with integrability. -/
def SinSqIntegral : Prop :=
  IntegrableOn (fun t => Real.sin t ^ 2 / t ^ 2) (Ioi 0) ∧
  ∫ t in Ioi (0:ℝ), Real.sin t ^ 2 / t ^ 2 = π / 2

theorem absIntegral_of (h : SinSqIntegral) : AbsIntegral := by
  intro z
  rcases eq_or_ne z 0 with hz | hz
  · subst hz; simp
  set a := |z| / 2 with ha
  have ha0 : 0 < a := by positivity
  set g : ℝ → ℝ := fun t => Real.sin t ^ 2 / t ^ 2
  have e : (fun t => (1 - Real.cos (t * z)) / t ^ 2) = fun t => (2 * a^2) * g (a * t) := by
    funext t; simp only [g]
    have hc : Real.cos (t * z) = 1 - 2 * Real.sin (a * t) ^ 2 := by
      rcases le_or_gt 0 z with h0 | h0
      · rw [show t * z = 2 * (a * t) by rw [ha, abs_of_nonneg h0]; ring,
          Real.cos_two_mul, Real.cos_sq']; ring
      · rw [show t * z = -(2 * (a * t)) by rw [ha, abs_of_neg h0]; ring, Real.cos_neg,
          Real.cos_two_mul, Real.cos_sq']; ring
    rw [hc]
    rcases eq_or_ne t 0 with ht | ht
    · subst ht; simp
    · field_simp; ring
  rw [e]
  have hi' : IntegrableOn (fun t => g (a * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 ha0).mpr (by rw [mul_zero]; exact h.1)
  refine ⟨hi'.const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 ha0, mul_zero, smul_eq_mul, h.2, ha]
  field_simp

end SG
end FangHuang

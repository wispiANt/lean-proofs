module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- Divide the Gaussian comparison error in §24.6(2) by the target
scale after pairing with an L² residual. Here P² = K and A bounds
α+β+1/K. Each term on the right is expressed in normalized scales. -/
theorem curvature_gaussian_error_scale (M P D Q A C : ℝ)
    (hM : 0 ≤ M) (hP : 1 ≤ P) (hD : 1 ≤ D) (hQ : 0 ≤ Q)
    (hAP : A ≤ 2/P) (hC : 0 ≤ C) (hCD : D ≤ C*M) :
    (Real.sqrt (M*Q/P^2) + Q/P + A*M/P + 1/P^2)*Real.sqrt (M*D)/D ≤
      (M/P)*Real.sqrt (Q/D) + Real.sqrt C*(M/P)*(Q/D) +
        2*(M/P)*Real.sqrt (M/P)/Real.sqrt P +
        Real.sqrt (M/P)/(P*Real.sqrt P) := by
  have hP' : 0 < P := by linarith
  have hD' : 0 < D := by linarith
  have hrootP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP'
  have hrootD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD'
  have hMD : Real.sqrt (M*D) ≤ Real.sqrt C * M := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hCD hM)).trans_eq ?_
    rw [show M*(C*M) = C*M^2 by ring, Real.sqrt_mul hC, Real.sqrt_sq hM]
  have hR : Real.sqrt (M*D)/D ≤ Real.sqrt M := by
    rw [Real.sqrt_mul hM]
    apply (div_le_iff₀ hD').mpr
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hd : 1 ≤ Real.sqrt D := by simpa using Real.sqrt_le_sqrt hD
    have h := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg D)
    simpa only [one_mul, ← sq, Real.sq_sqrt hD'.le] using h
  have ha : Real.sqrt (M*Q/P^2)*Real.sqrt (M*D)/D =
      (M/P)*Real.sqrt (Q/D) := by
    rw [Real.sqrt_div (mul_nonneg hM hQ), Real.sqrt_sq hP'.le, Real.sqrt_mul hM,
      Real.sqrt_mul hM, Real.sqrt_div hQ]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hM, Real.sq_sqrt hD'.le]
    ring
  have hb : (Q/P)*Real.sqrt (M*D)/D ≤ Real.sqrt C*(M/P)*(Q/D) := calc
    _ ≤ (Q/P)*(Real.sqrt C*M)/D := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMD (by positivity)) hD'.le
    _ = _ := by ring
  have hscale : Real.sqrt M = Real.sqrt (M/P)*Real.sqrt P := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ M/P)]
    congr 1
    exact (div_mul_cancel₀ _ hP'.ne').symm
  have h₁ : (A*M/P)*Real.sqrt (M*D)/D ≤
      2*(M/P)*Real.sqrt (M/P)/Real.sqrt P := calc
    _ = (A*M/P)*(Real.sqrt (M*D)/D) := by ring
    _ ≤ ((2/P)*M/P)*Real.sqrt M := mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAP hM) hP'.le)
      hR (by positivity) (by positivity)
    _ = _ := by
      rw [hscale]
      field_simp
      ring_nf
      rw [Real.sq_sqrt hP'.le]
      ring
  have h₂ : (1/P^2)*Real.sqrt (M*D)/D ≤ Real.sqrt (M/P)/(P*Real.sqrt P) := calc
    _ = (1/P^2)*(Real.sqrt (M*D)/D) := by ring
    _ ≤ (1/P^2)*Real.sqrt M := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by
      rw [hscale]
      field_simp
      ring_nf
      rw [Real.sq_sqrt hP'.le]
      ring
  simp only [add_mul, add_div]
  linarith only [ha,hb,h₁,h₂]

end WindowTree

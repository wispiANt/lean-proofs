module

public import Joined.GaussianIntegral
public import Joined.TripleConditionalAlgebra

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Window.Pairs
set_option maxHeartbeats 1800000

private theorem normalized_factor (N A e : ℝ) (he : 0 ≤ e)
    (hA : 0 < A) (h : N = e*A) :
    Real.sqrt N * (Real.sqrt A)⁻¹ = Real.sqrt e := by
  rw [h, Real.sqrt_mul he, mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hA).ne']

private theorem affine_integral (m σ q u : ℝ) (hσ : 0 ≤ σ) (hq : 0 ≤ q) :
    (∫ x, Real.exp (-(q*(u-x)^2)/2) ∂gaussianReal m σ.toNNReal) =
      (Real.sqrt (1+q*σ))⁻¹ * Real.exp (-(q*(u-m)^2)/(2*(1+q*σ))) := by
  have ht := quadratic_integral (u-m) σ.toNNReal q hq
  rw [Real.coe_toNNReal _ hσ, ← gaussianReal_map_const_sub, integral_map
    (by fun_prop) (by fun_prop)] at ht
  exact ht

theorem triple_conditional_weights (a d : ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 0 < d)
    (hden : 0 < 2 * (1+a)^2 * (1+d*(v : ℝ)) - 3*d*(1+a)*(v : ℝ)) :
    let L := 1+a
    let D := tripleStrength a d v
    let N := 1+D*L*(v : ℝ)
    let p := D/2
    let q := 2*D/3
    let σ := L*(1-2*a)*(v : ℝ)
    let J := 1+q*(σ/(1-a))
    let h := q*(L/(2*(1-a)))^2/J
    let outer (s : ℝ) := Real.sqrt N * Real.exp (-(q*s^2)/2)
    let inner (t : ℝ) := Real.sqrt N * Real.exp (-(p*t^2)/2)
    let parent (u : ℝ) := Real.sqrt (N/J) * Real.exp (-(h*u^2)/2)
    (∀ u, (∫ s, outer s ∂gaussianReal (L/(2*(1-a))*u) (σ/(1-a)).toNNReal) = parent u) ∧
    (∀ x, (∫ s, outer s ∂gaussianReal (-L*x) (σ/2).toNNReal) = normalizedTilt d v x) ∧
    (∀ x, (∫ t, inner t * parent (2*x-t)
      ∂gaussianReal (L*x) ((1-a^2)*(v : ℝ)).toNNReal) = normalizedTilt d v x) := by
  intro L D N p q σ J h outer inner parent
  let s := (1-a^2)*(v : ℝ)
  let A := 1+p*s
  let B := 1+h*(s/A)
  obtain ⟨hD,hσ,hs,hqL,hN,hprod,hexp⟩ := triple_conditional_algebra a d v ha ha' hd hden
  change 0 < D at hD
  change 0 ≤ σ at hσ
  change 0 ≤ s at hs
  change q*L^2 = d*(1+q*(σ/2)) at hqL
  change N = (1+d*(v : ℝ))*(1+q*(σ/2)) at hN
  change N^2 = (1+d*(v : ℝ))*A*B*J at hprod
  change p*L^2/A+h*(2-L/A)^2/B = d at hexp
  have hu : 0 < 1-a := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hN' : 0 < N := by rw [hN]; positivity
  have hh : 0 ≤ h := by unfold h; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro u
    unfold outer parent
    rw [integral_const_mul, quadratic_integral _ _ _ hq.le, Real.coe_toNNReal _ (by positivity),
      ← mul_assoc, normalized_factor N J (N/J) (by positivity) hJ (by field_simp)]
    congr 2
    unfold h
    change -(q*(L/(2*(1-a))*u)^2)/(2*J) = _
    ring
  · intro x
    unfold outer normalizedTilt
    rw [integral_const_mul, quadratic_integral _ _ _ hq.le, Real.coe_toNNReal _ (by positivity),
      ← mul_assoc, normalized_factor N _ _ (by positivity) (by positivity) hN]
    congr 2
    rw [mul_pow, neg_sq, ← mul_assoc, hqL]
    field_simp
  · intro x
    have hj : (∫ t, parent (2*x-t) ∂gaussianReal (L*x/A) (s/A).toNNReal) =
        Real.sqrt (N/J) * ((Real.sqrt B)⁻¹ *
          Real.exp (-(h*(2*x-L*x/A)^2)/(2*B))) := by
      unfold parent
      rw [integral_const_mul]
      exact congrArg (Real.sqrt (N/J) * ·) (affine_integral (L*x/A) (s/A) h (2*x) (by positivity) hh)
    change (∫ t, (Real.sqrt N * Real.exp (-(p*t^2)/2)) * parent (2*x-t)
        ∂gaussianReal (L*x) s.toNNReal) = _
    simp_rw [mul_assoc (Real.sqrt N)]
    rw [integral_const_mul, quadratic_test_integral _ _ _ hp.le _ (by unfold parent; fun_prop),
      Real.coe_toNNReal _ hs]
    change Real.sqrt N * ((Real.sqrt A)⁻¹ * Real.exp (-(p*(L*x)^2)/(2*A)) *
      ∫ t, parent (2*x-t) ∂gaussianReal (L*x/A) (s/A).toNNReal) = _
    rw [hj]
    have hfac : Real.sqrt N * Real.sqrt (N/J) * (Real.sqrt A)⁻¹ * (Real.sqrt B)⁻¹ =
        Real.sqrt (1+d*(v : ℝ)) := by
      rw [← Real.sqrt_mul hN'.le, mul_assoc, ← mul_inv, ← Real.sqrt_mul hA.le]
      apply normalized_factor _ _ _ (by positivity) (by positivity)
      field_simp
      linarith only [hprod]
    have he : -(p*(L*x)^2)/(2*A) + -(h*(2*x-L*x/A)^2)/(2*B) = -(d*x^2)/2 := by
      rw [← hexp]
      ring
    unfold normalizedTilt
    rw [← hfac, ← he, Real.exp_add]
    ring

end Window.Pairs

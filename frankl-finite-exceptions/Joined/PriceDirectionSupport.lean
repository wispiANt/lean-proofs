module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Joined.PriceSphere

@[expose] public section

/-! Rotational projections and the directional lower bound in the
mean-correction step of Theorem 4.1. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Diffuse

/-- Equal-length directions have the same projection law under the
rotation-invariant sphere measure. -/
theorem priceSphereLaw_projection_eq {n : ℕ} (v w : Vec n) (h : ‖v‖ = ‖w‖) :
    (priceSphereLaw n).map (fun x => inner ℝ v x) =
      (priceSphereLaw n).map (fun x => inner ℝ w x) := by
  by_cases he : v = w
  · simp [he]
  let d := v - w
  let U := (Submodule.span ℝ ({d} : Set (Vec n))).reflection
  let R := U.trans (LinearIsometryEquiv.neg ℝ)
  have hd : d ≠ 0 := sub_ne_zero.mpr he
  have hnorm : 0 < ‖d‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hprod : 2*inner ℝ d v = ‖d‖^2 := by
    dsimp [d]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm w v, h]
    ring
  have hRv : R v = w := by
    change -(U v) = w
    rw [show U v = (Submodule.span ℝ ({d} : Set (Vec n))).reflection v from rfl,
      Submodule.reflection_singleton_apply, two_smul, ← add_smul]
    have hfrac : 2 * (inner ℝ d v / ‖d‖^2) = 1 := by
      rw [← mul_div_assoc, hprod, div_self hnorm.ne']
    rw [← two_mul]
    change -( (2 * (inner ℝ d v / ‖d‖^2)) • d - v) = w
    rw [hfrac, one_smul]
    dsimp [d]
    abel
  have hm₁ : Measurable (fun x => inner ℝ w x) := (innerSL ℝ w).continuous.measurable
  have hcomp : (fun x => inner ℝ w x) ∘ R = (fun x => inner ℝ v x) := by
    funext x
    rw [Function.comp_apply, ← hRv, R.inner_map_map]
  rw [← hcomp, ← Measure.map_map hm₁ R.continuous.measurable, (priceSphereLaw_invariant R).map_eq]

/-- A capped measure with at least three quarters of a unit of mass has
a uniform absolute first moment outside any slab carrying at most one
quarter of its mass. -/
theorem price_direction_absolute_lower {n : ℕ} (ν : Measure (Vec n)) [IsFiniteMeasure ν]
    (v : Vec n) (d : ℝ) (hd : 0 ≤ d)
    (hint : Integrable (fun x => |inner ℝ v x|) ν)
    (hslab : ν.real {x | |inner ℝ v x| ≤ d} ≤ 1/4)
    (hmass : 3/4 ≤ ν.real univ) :
    d/2 ≤ ∫ x, |inner ℝ v x| ∂ν := by
  let S := {x : Vec n | |inner ℝ v x| ≤ d}
  have hS : MeasurableSet S := measurableSet_le
    (continuous_abs.comp (innerSL ℝ v).continuous).measurable measurable_const
  have hc : 1/2 ≤ ν.real Sᶜ := by
    rw [measureReal_compl hS]
    change ν.real S ≤ 1/4 at hslab
    linarith
  have hbelow : d * ν.real Sᶜ ≤ ∫ x in Sᶜ, |inner ℝ v x| ∂ν :=
    setIntegral_ge_of_const_le_real hS.compl (measure_ne_top _ _)
      (fun x hx => (lt_of_not_ge (show ¬ |inner ℝ v x| ≤ d from hx)).le) hint.integrableOn
  have hsub := setIntegral_le_integral (s := Sᶜ) hint (ae_of_all _ fun x => abs_nonneg (inner ℝ v x))
  exact (show d/2 ≤ d*ν.real Sᶜ by linarith [mul_le_mul_of_nonneg_left hc hd]).trans
    (hbelow.trans hsub)

/-- From the absolute moment and a small signed mean one obtains the
positive directional support used in Step 3 of the price theorem. -/
theorem price_direction_positive_lower {n : ℕ} (ν : Measure (Vec n)) [IsFiniteMeasure ν]
    (v : Vec n) (d : ℝ) (hd : 0 ≤ d)
    (hint : Integrable (fun x => inner ℝ v x) ν)
    (hslab : ν.real {x | |inner ℝ v x| ≤ d} ≤ 1/4)
    (hmass : 3/4 ≤ ν.real univ)
    (hmean : |∫ x, inner ℝ v x ∂ν| ≤ d/4) :
    d/8 ≤ ∫ x, max 0 (inner ℝ v x) ∂ν := by
  have habs := price_direction_absolute_lower ν v d hd hint.abs hslab hmass
  have hpoint (x : Vec n) : max 0 (inner ℝ v x) =
      (|inner ℝ v x| + inner ℝ v x)/2 := by
    rcases le_total 0 (inner ℝ v x) with hx | hx
    · rw [max_eq_right hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_left hx, abs_of_nonpos hx]
      ring
  simp_rw [hpoint, integral_div]
  rw [integral_add hint.abs hint]
  linarith [(abs_le.mp hmean).1]

end Diffuse

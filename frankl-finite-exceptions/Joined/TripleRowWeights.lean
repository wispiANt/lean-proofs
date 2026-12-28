module

public import Joined.GaussianSum
public import Joined.SmoothParts
public import Joined.TripleConditional
public import Joined.TripleProductLine

@[expose] public section

open MeasureTheory ProbabilityTheory
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem shifted_sub (m t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂gaussianReal m t.toNNReal) = gaussianMean (Real.sqrt t) (fun z => f (m-z)) := by
  have hm : gaussianReal m t.toNNReal = (gaussianReal 0 t.toNNReal).map (fun z => m-z) := by
    rw [gaussianReal_map_const_sub,sub_zero]
  rw [hm,integral_map (by fun_prop) hf.aestronglyMeasurable,
    WindowCompare.gaussian_integral_scaled _ (by fun_prop),Real.coe_toNNReal _ ht]
  rfl

theorem triple_row_weights (a d : ℝ) (v : ℝ≥0)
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
    let outer := tripleProductWeight q.toNNReal 0 (Real.sqrt N) (1/2,1) (-1,1)
    let single := tripleProductWeight q.toNNReal 0 (Real.sqrt N) (-1,1) (1/2,1)
    let inner := tripleProductWeight p.toNNReal h.toNNReal (Real.sqrt N * Real.sqrt (N/J)) (1,1) (-1,1)
    let reverse := tripleProductWeight p.toNNReal h.toNNReal (Real.sqrt N * Real.sqrt (N/J)) (-1,1) (1,1)
    (∀ x, gaussianMean (Real.sqrt (σ/(1-a))) (fun z => outer x (-(a/(1-a))*x+z)) =
      Real.sqrt (N/J) * Real.exp (-(h*x^2)/2)) ∧
    (∀ x, gaussianMean (Real.sqrt (2*σ)) (fun z => single x (-(2*a)*x+z)) =
      normalizedTilt d v x) ∧
    (∀ x, gaussianMean (Real.sqrt ((1-a^2)*(v:ℝ))) (fun z => inner x (-a*x+z)) =
      normalizedTilt d v x) ∧
    (∀ x, gaussianMean (Real.sqrt ((1-a^2)*(v:ℝ))) (fun z => reverse x (-a*x+z)) =
      normalizedTilt d v x) := by
  intro L D N p q σ J h outer single inner reverse
  obtain ⟨hD,hσ,hs,_⟩ := triple_conditional_algebra a d v ha ha' hd hden
  change 0 < D at hD
  change 0 ≤ σ at hσ
  have hu : 0 < 1-a := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hh : 0 ≤ h := by unfold h; positivity
  obtain ⟨ho,hi,hj⟩ := triple_conditional_weights a d v ha ha' hd hden
  have hr (x y : ℝ) : reverse x y = inner x y := by
    unfold reverse inner tripleProductWeight
    dsimp
    rw [show x*(-1)+y*1 = -(x*1+y*(-1)) by ring,neg_sq]
  simp only [hr,and_self]
  dsimp only at ho hi hj
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [← ho x,shifted_sub _ _ (show 0 ≤ σ/(1-a) by positivity) _ (by fun_prop)]
    apply congrArg (gaussianMean _)
    funext z
    simp only [outer,tripleProductWeight,NNReal.coe_zero,Real.coe_toNNReal _ hq,
      Nat.cast_ofNat,zero_mul,add_zero]
    change _ = Real.sqrt N * Real.exp (-(q*(L/(2*(1-a))*x-z)^2)/2)
    rw [show x*(1/2)+(-(a/(1-a))*x+z)*(-1) = L/(2*(1-a))*x-z by
      unfold L; field_simp; ring]
  · intro x
    have hm : gaussianReal (-L*x) (σ/2).toNNReal =
        (gaussianReal 0 (σ/2).toNNReal).map (fun z => -L*x+z) := by
      rw [gaussianReal_map_const_add,zero_add]
    rw [← hi x,hm,integral_map (by fun_prop) (by fun_prop),
      WindowCompare.gaussian_integral_scaled _ (by fun_prop),Real.coe_toNNReal _ (by positivity)]
    have he : Real.sqrt (σ/2) = Real.sqrt (2*σ)/2 := by
      rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (2*σ)/2 by positivity),div_pow,Real.sq_sqrt (by positivity)]
      congr 1; ring
    unfold gaussianMean
    apply integral_congr_ae
    filter_upwards with z
    simp only [single,tripleProductWeight,NNReal.coe_zero,Real.coe_toNNReal _ hq,
      Nat.cast_ofNat,zero_mul,add_zero]
    rw [show x*(-1)+(-(2*a)*x+Real.sqrt (2*σ)*z)*(1/2) = -L*x+Real.sqrt (σ/2)*z by
      rw [he]; unfold L; ring]
  · intro x
    rw [← hj x,shifted_sub _ _ hs _ (by fun_prop)]
    apply congrArg (gaussianMean _)
    funext z
    conv_lhs => simp only [inner,tripleProductWeight,Real.coe_toNNReal _ hp,Real.coe_toNNReal _ hh,
        Nat.cast_ofNat,neg_add,add_div,Real.exp_add]
    rw [show x*1+(-a*x+z)*(-1) = L*x-z by unfold L; ring,
      show x*1+(-a*x+z)*1 = 2*x-(L*x-z) by unfold L; ring]
    apply mul_mul_mul_comm

end Window.Pairs

module

public import Nikiforov.Completion
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Nikiforov.Completion

def g (q x : ℝ) := x * |x|^q

theorem abs_sq (q x : ℝ) : (x^2)^(q/2) = |x|^q := by
  rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_ofNat, show 2*(q/2) = q by ring]

theorem power_deriv {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t|^(2+q)) ((2+q)*g q x) x := by
  have he : (fun t : ℝ => |t|^(2+q)) = fun t => (t^2)^((2+q)/2) :=
    funext fun t => (abs_sq _ _).symm
  rw [he]
  convert (((hasDerivAt_id' x).pow 2).rpow_const
    (Or.inr (by linarith : 1 ≤ (2+q)/2))) using 1
  simp only [Pi.pow_apply]
  rw [show (2+q)/2-1 = q/2 by ring,abs_sq,g]
  norm_num
  ring

theorem g_deriv {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasDerivAt (g q) ((1+q)*|x|^q) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ => |t|^q) :=
      continuous_abs.rpow_const (fun _ => Or.inr hq.le)
    rw [abs_zero, Real.zero_rpow hq.ne', mul_zero]
    have hh : Tendsto (fun t : ℝ => |t|^q) (𝓝[≠] 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ => |t|^q) (𝓝[≠] 0) (𝓝 (|(0:ℝ)|^q)) :=
        hc.continuousAt.continuousWithinAt
      rwa [abs_zero,Real.zero_rpow hq.ne'] at ht
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp [g,hn]
  have he : g q = fun t : ℝ => t * (t^2)^(q/2) := funext fun t => by simp [g,abs_sq]
  rw [he]
  have hn := pow_ne_zero 2 hx
  convert (hasDerivAt_id' x).mul (((hasDerivAt_id' x).pow 2).rpow_const
    (p := q/2) (Or.inl hn)) using 1
  simp only [Pi.pow_apply]
  rw [Real.rpow_sub_one hn, abs_sq]
  norm_num
  field_simp

theorem convex_tangent {f : ℝ → ℝ} {x d : ℝ} (h : ConvexOn ℝ univ f)
    (hd : HasDerivAt f d x) (y : ℝ) : f x + d*(y-x) ≤ f y := by
  rcases lt_trichotomy x y with ht|ht|ht
  · have H := h.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) ht hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr ht)] at H
    linarith
  · simp [ht]
  have H := h.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) ht hd
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr ht)] at H
  linarith

def defect (a b q x : ℝ) := a*x^2 + b*x^4 - |x|^(2+q)
def defect' (a b q x : ℝ) := 2*a*x+4*b*x^3-(2+q)*g q x

theorem majorant {a b q : ℝ} (hq : 0 < q)
    (hm : ∀ t : ℝ, (2+q)*(1+q)*|t|^q ≤ 2*a + 12*b*t^2) (x y : ℝ) :
    defect a b q x + defect' a b q x * (y-x) ≤ defect a b q y := by
  have hd (t : ℝ) : HasDerivAt (defect a b q) (defect' a b q t) t := by
    unfold defect defect'
    convert ((((hasDerivAt_id' t).pow 2).const_mul a).add
      (((hasDerivAt_id' t).pow 4).const_mul b)).sub (power_deriv hq t) using 1
    norm_num
    ring
  have he (t : ℝ) : HasDerivAt (defect' a b q)
      (2*a+12*b*t^2-(2+q)*(1+q)*|t|^q) t := by
    unfold defect'
    convert (((hasDerivAt_id' t).const_mul (2*a)).add
      (((hasDerivAt_id' t).pow 3).const_mul (4*b))).sub
        ((g_deriv hq t).const_mul (2+q)) using 1
    norm_num
    ring
  refine convex_tangent ?_ (hd x) y
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => (he t).hasDerivWithinAt) (fun t _ => sub_nonneg.mpr (hm t))

end Nikiforov.Completion

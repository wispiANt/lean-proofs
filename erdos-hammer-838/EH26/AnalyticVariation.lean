module

public import EH26.AnalyticDyadic

/-! A two-point relative entropy estimate without square roots. At small
coordinates, vary the tangent width by a factor of 1 ± 1/a. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical

variable {x y z a s : R}

def drift (x y : R) := x*(L y-L x) - (x-y)

def charge (a x y : R) := 2*(x*L x) + 2*(a*a)*drift x y

theorem driftNN (h : UnitWidth x) (g : UnitWidth y) : 0 ≤ drift x y := by
  have := tangent h g; unfold drift; grind

theorem chargeNN (h : UnitWidth x) (g : UnitWidth y) (a : R) : 0 ≤ charge a x y := by
  have := nnProd (show 0 ≤ x by have := h.1; grind) (nn h)
  have := nnProd (sqNN a) (driftNN h g)
  unfold charge; grind

theorem twice (h : UnitWidth x) (g : UnitWidth y) (w : UnitWidth z)
    (p : 2 ≤ a) (u : s = 1 ∨ s = -1) (e : a*z = (a+s)*x) :
    a*s*(y-x) ≤ x + 2*(a*a)*drift x y := by
  have t : 0 ≤ a*(a+s) := nnProd (by grind) (by grind)
  have c := mul_le_mul_of_nonneg_left (tangent h w) t
  have b := mul_le_mul_of_nonneg_left (tangent w g) (sqNN a)
  rw [show a*a*(z*(L y-L z)) = a*(a+s)*(x*(L y-L z)) by grind] at b
  have d : a*(a+s)*(x-z) + a*a*(z-y) ≤ a*(a+s)*(x*(L y-L x)) := by grind
  have r : a*(a+s)*(x-z) + a*a*(z-y) = a*(a+s)*(x-y) + a*s*(y-x) - x := by
    rcases u with rfl | rfl <;> grind
  rw [r] at d
  have v : a*(a+s) ≤ 2*(a*a) := by
    have := mul_le_mul_of_nonneg_left (show a+s ≤ 2*a by grind) (show 0 ≤ a by grind)
    grind
  have m := mul_le_mul_of_nonneg_right v (driftNN h g)
  unfold drift at m ⊢
  grind

theorem small (h : UnitWidth x) (g : UnitWidth y) (f : 2*x ≤ 1)
    (p : 2 ≤ a) (u : s = 1 ∨ s = -1) :
    a*s*(y-x) ≤ charge a x y := by
  let z := ((a+s)*x)*a⁻¹
  have e : a*z = (a+s)*x := reduce (by grind) _
  have w : UnitWidth z := by
    constructor
    · have := R.mul_pos (show 0 < a+s by grind) h.1
      by_cases b : 0 < z
      · exact b
      have := mul_le_mul_of_nonneg_left (show z ≤ 0 by grind) (show 0 ≤ a by grind)
      grind
    · apply cancel (show 0 < a by grind)
      have := mul_le_mul_of_nonneg_right (show a+s ≤ 2*a by grind)
        (show 0 ≤ x by have := h.1; grind)
      have := mul_le_mul_of_nonneg_left f (show 0 ≤ a by grind)
      grind
  have b := twice h g w p u e
  have := mul_le_mul_of_nonneg_left (show 1 ≤ 2*L x by have := low h; grind)
    (show 0 ≤ x by have := h.1; grind)
  unfold charge; grind

def part (x : R) := if 0 ≤ x then x else 0

theorem partNN (x : R) : 0 ≤ part x := by unfold part; split <;> grind

theorem partGe (x : R) : x ≤ part x := by unfold part; split <;> grind

theorem partSwap (x y : R) : part (x-y) = part (y-x) + (x-y) := by
  unfold part; split <;> split <;> grind

theorem signed (h : UnitWidth x) (g : UnitWidth y) (p : 2 ≤ a)
    (u : s = 1 ∨ s = -1) (f : 0 < s*(y-x) → 2*x ≤ 1) :
    a*part (s*(y-x)) ≤ charge a x y := by
  by_cases c : 0 < s*(y-x)
  · have := small h g (f c) p u
    rw [part,if_pos (show 0 ≤ s*(y-x) by grind)]
    grind
  have : part (s*(y-x)) = 0 := by unfold part; split <;> grind
  rw [this]
  have := chargeNN h g a; grind

end EH26.Analytic

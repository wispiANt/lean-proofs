module

public import EH26.AnalyticLog

/-! Support the real information by one dyadic line at each width.
The same doubling argument gives a cutoff bound for discarded widths. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical

variable {x y z : R}

theorem castLe {a b : Rat} (h : a ≤ b) : R.rat a ≤ R.rat b :=
  fun e => Rat.not_lt.mpr h ((R.lt_rat ..).mp e)

theorem castNN {a : Nat} : (0:R) ≤ R.rat (a:Rat) := castLe Rat.natCast_nonneg

theorem dyadic_near (h : UnitWidth x) (u : 1 ≤ 2*x) : L x ≤ 2*(1-x) := by
  have := mul_le_mul_of_nonneg_right u (nn h)
  have := high h
  grind

theorem double (h : UnitWidth x) (u : 2*x ≤ 1) : L x ≤ L (2*x)+1 := by
  have := tangent h (show UnitWidth (2*x) from ⟨by have := h.1; grind,u⟩)
  apply cancel h.1; grind

theorem line (h : UnitWidth x) :
    ∃ j : Nat, L x ≤ 2*(R.rat ((j:Rat)+1) - R.rat ((2:Rat)^j) * x) := by
  obtain ⟨q,hq,b⟩ := R.dense h.1
  have a : 0 < q := (R.lt_rat ..).mp hq
  let n := Potential.level q
  have e : 1 ≤ R.rat ((2:Rat)^n)*x := by
    have c : (1:R) ≤ R.rat ((2:Rat)^n*q) := castLe (Potential.crossing a).1
    rw [← R.mul_rat] at c
    have := mul_lt_mul_of_pos_left b ((R.lt_rat ..).mpr
      (Rat.pow_pos (n:=n) (by decide : (0:Rat)<2)))
    grind
  clear hq a b
  clear_value n
  induction n generalizing x with
  | zero =>
    refine ⟨0,?_⟩
    rw [Rat.pow_zero, Rat.natCast_ofNat, Rat.zero_add]
    rw [Rat.pow_zero] at e
    change 1 ≤ (1:R)*x at e
    change L x ≤ 2*(1-1*x)
    have := high h; rw [show x = 1 by have := h.2; grind,logOne]; grind
  | succ n ih =>
    by_cases w : 1 ≤ 2*x
    · refine ⟨0,?_⟩
      rw [Rat.pow_zero,Rat.natCast_ofNat,Rat.zero_add]
      change L x ≤ 2*(1-1*x)
      have := dyadic_near h w; grind
    rw [Rat.pow_succ,← R.mul_rat] at e
    change 1 ≤ R.rat ((2:Rat)^n)*2*x at e
    obtain ⟨j,c⟩ := ih (x:=2*x) ⟨by have := h.1; grind,by grind⟩ (by grind)
    refine ⟨j+1,?_⟩
    rw [Rat.pow_succ,← R.mul_rat,Rat.natCast_add,Rat.natCast_ofNat,← R.add_rat]
    change L x ≤ 2*(R.rat ((j:Rat)+1) + 1 - R.rat ((2:Rat)^j)*2*x)
    have := double h (by grind)
    grind

theorem tail (h : UnitWidth x) (n : Nat) :
    x*L x ≤ R.rat (n:Rat)*x + R.rat ((1/2:Rat)^n) := by
  induction n generalizing x with
  | zero =>
    rw [Rat.pow_zero,Rat.natCast_ofNat]
    change x*L x ≤ 0*x + 1
    have := high h; have := h.1; grind
  | succ n ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat,← R.add_rat]
    change x*L x ≤ (R.rat (n:Rat)+1)*x + R.rat ((1/2:Rat)^(n+1))
    by_cases w : 1 ≤ 2*x
    · have := high h
      have := nnProd (castNN (a:=n)) (show 0 ≤ x by grind)
      have t : (0:R) ≤ R.rat ((1/2:Rat)^(n+1)) := castLe (Rat.pow_nonneg (Rat.le_of_lt ((Rat.lt_div_iff (by decide)).mpr (by grind))))
      grind
    have e := ih (x:=2*x) ⟨by have := h.1; grind,by grind⟩
    have := mul_le_mul_of_nonneg_left (double h (by grind)) (show 0 ≤ x by have := h.1; grind)
    have k : R.rat ((1/2:Rat)^(n+1))*2 = R.rat ((1/2:Rat)^n) := by
      change R.rat _ * R.rat 2 = _
      rw [R.mul_rat,Rat.pow_succ,Rat.mul_assoc,show (1/2:Rat)*2=1 from Rat.div_mul_cancel (by decide),Rat.mul_one]
    grind

end EH26.Analytic

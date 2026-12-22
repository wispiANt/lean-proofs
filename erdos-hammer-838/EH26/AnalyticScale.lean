module

public import EH26.AnalyticBudget
public import EH26.AnalyticShift

/-! At ratio 2^(40 v), the discarded positions cost O(v/ratio).
Include two units of rounding slack before the rational scale selection. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)
open EH25.Opt (cap)
open Cells.Grid (loglog)
variable {k d t i : Nat} {F : Frame k d} {P : Posterior F}

open Param (density ratio relative steps mismatch)
open Slack.Construction (Assignment)

def error (C d : Nat) := R.rat ((C:Rat)/ratio d)
def constant (k C : Nat) := 41*C + cap k + 2

theorem ratioPos (d : Nat) : 0 < (ratio d:Rat) :=
  Rat.natCast_pos.mpr (show 0 < ratio d by have := Param.wide d; omega)

theorem errorPos (d : Nat) : 0 < error 1 d := by
  rw [error,Rat.natCast_ofNat]
  exact (R.lt_rat ..).mpr ((Rat.lt_div_iff (ratioPos d)).mpr (by grind))

theorem roundingRoom (k C d : Nat) :
    (R.rat ((40*loglog d:Nat):Rat)+1) * error C d +
      R.rat (cap k:Rat)*R.rat ((1/2:Rat)^(40*loglog d)) + 2*error 1 d ≤
      R.rat (mismatch (constant k C) d) := by
  let v := loglog d
  have p := ratioPos d
  have a : (1/2:Rat)^(40*v) * (ratio d:Rat) = 1 := by
    unfold Param.ratio v
    rw [Rat.natCast_pow,Rat.natCast_ofNat,← pow_mul,
      show (1/2:Rat)*2=1 by decide +kernel,one_pow]
  have b : (1:Rat) ≤ v := by
    have := Rat.natCast_le_natCast.mpr (show 1 ≤ v by unfold v loglog; omega)
    simpa using this
  have m : (((40*v:Nat):Rat)+1) * ((C:Rat)/(ratio d:Rat)) +
      (cap k:Rat)*(1/2:Rat)^(40*v) + 2*((1:Rat)/(ratio d:Rat)) ≤
      mismatch (constant k C) d := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [mismatch,Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.add_mul,Rat.add_mul,
      Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_assoc,a,Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt p)]
    have u := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=cap k))
    have w := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=C))
    change _ ≤ ((constant k C*v:Nat):Rat)
    simp only [constant,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind
  have z := castLe m
  rw [← R.add_rat,← R.add_rat,← R.mul_rat,← R.mul_rat,← R.mul_rat,← R.add_rat] at z
  rw [error,error,Rat.natCast_ofNat]
  exact z

theorem adjacent {C T : Nat} {B : Assignment P (P.Separated t i)}
    (D : Transport B T (error C d)) (A : Layout P T i) :
    labelRate B.W + 2*error 1 d ≤ cellRate A + R.rat (mismatch (constant k C) d) := by
  have := D.shift A (40*loglog d)
  have := roundingRoom k C d
  grind

theorem lightMesh {j : Nat} (hj : j ≤ steps d)
    (light : ∀ z ∈ P.xs, 3*P.μ z ≤ 4*limit k d) :
    ∀ z ∈ P.xs, 2*(Param.mesh (cap k) d j:Rat)*P.μ z ≤ 1 := by
  intro z hz
  let r := Cells.Grid.largest (cap k) d
  have b : (Param.mesh (cap k) d j:Rat) ≤ r :=
    Rat.natCast_le_natCast.mpr (Param.mesh_bounds (cap k) d hj).2
  have four : 4 ≤ (r:Rat) := by
    have a : 4 ≤ r := Nat.pow_le_pow_right (n:=2) (by decide)
      (show 2 ≤ Cells.Grid.gridBits (cap k) d by unfold Cells.Grid.gridBits loglog; omega)
    simpa using Rat.natCast_le_natCast.mpr a
  have e : limit k d * (r:Rat)^2 = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by grind : 0 < (r:Rat))))
  rw [Rat.pow_succ,Rat.pow_one] at e
  have l := Rat.le_of_lt (Param.heavy_bounds (cap k) d).1
  have a := Rat.mul_le_mul_of_nonneg_right four
    (Rat.mul_nonneg (show 0 ≤ limit k d from l) (Rat.natCast_nonneg (a:=r)))
  have u := Rat.mul_le_mul_of_nonneg_left (light z hz) (Rat.natCast_nonneg (a:=r))
  have v := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (P.pos z hz))
  grind

end EH26.Analytic

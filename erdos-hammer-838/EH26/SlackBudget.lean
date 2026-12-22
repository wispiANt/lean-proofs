module

public import EH26.SlackCharges

/-! The extra charge of all preliminary steps fits the original
gain scale by increasing the constant by two. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Cells.Grid (logL loglog)
open EH25.Opt (cap)
variable {X : Type} {C : Nat}

namespace Program
variable (A : Program F X C)

theorem roll (b : State F (Memory F X)) :
    due (A.machine.turn b) ≤
      2*A.record Action.find b + 2*(Param.letter F.q:Rat)*A.record Action.scan b +
      quality d C * information (A.machine.turn b) +
      Action.allowance d * A.record Action.split b + A.record Action.sideCost b := by
  rcases b with ⟨P,x,_|⟨s,j⟩⟩
  · exact (A.action (P,x)).first_fee
  change due (carry P ((A.action s).second j)) ≤ 2*0 + 2*(Param.letter F.q:Rat)*0 +
    quality d C*information (carry P ((A.action s).second j)) + Action.allowance d*0 + 0
  simp only [Rat.mul_zero,Rat.add_zero,Rat.zero_add]
  by_cases h : P = (A.action s).first.after j
  · subst P; rw [carry_eq]; exact (A.action s).second_fee j
  rw [carry,dif_neg h]
  exact Action.pad_fee _

theorem information_bound (s : State F X) (n : Nat) (start : energy s.1 ≤ d) :
    A.machine.meter (beginPair s) (fun b => information (A.machine.turn b)) n ≤ 2*(d:Rat) := by
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left start (show (0:Rat) ≤ 2 by decide))
  rw [← Rat.one_mul (A.machine.meter ..)]
  apply A.machine.debit _ n _ (fun b => 2*energy b.1) _
    (fun b => Rat.mul_nonneg (by decide) (energy_nn _))
  intro b
  rw [Rat.one_mul,Law.scale]
  exact budget _

theorem extra (s : State F X) (n : Nat) (start : energy s.1 ≤ d) :
    Action.allowance d * A.machine.meter (beginPair s) (A.record Action.split) (2*n) ≤
      4*(d:Rat)/(loglog d:Rat)^2 := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (A.split_bound s n start)
    (Rat.le_of_lt (div_pos (Param.density_pos d) (Rat.pow_pos (Param.vpos d)))))
  unfold Param.dense
  have e := Rat.div_mul_cancel (a:=4*(d:Rat)) (Rat.ne_of_gt (Param.density_pos d))
  rw [Rat.div_def _ ((loglog d:Rat)^2),Rat.div_def (4*(d:Rat)) ((loglog d:Rat)^2)]
  rw [Rat.mul_comm,← Rat.mul_assoc,e]
  exact Rat.le_refl

theorem gain (s : State F X) (n : Nat) (start : energy s.1 ≤ d)
    (side : A.machine.meter (beginPair s) (A.record Action.sideCost) (2*n) ≤
      2*((C:Rat)*logL d + (d:Rat)*Param.trunc (cap k) F.q d)) :
    (A.machine.run (beginPair s) (2*n)).mean
      (fun z => (Ledger.g A.machine (beginPair s) z:Rat)) ≤
       4*Param.gain (cap k) (C+2) F.q d := by
  have m := A.machine.meter_le (beginPair s) _ _ (2*n) A.roll
  simp only [Machine.meter_add,Machine.meter_scale] at m
  have h := A.find_bound s n
  unfold limit at h
  have t := Rat.mul_le_mul_of_nonneg_left (A.scan_bound s n)
    (Rat.natCast_nonneg (a:=Param.letter F.q))
  have u := Rat.mul_le_mul_of_nonneg_left (A.information_bound s (2*n) start) (quality_nn d C)
  have v := Ledger.bound A.machine (beginPair s) (2*n)
  have w := A.extra s n start
  have := Rat.natCast_nonneg (a:=logL d)
  unfold quality at m u
  unfold Param.gain
  simp only [Rat.div_def,Rat.natCast_add,Rat.natCast_ofNat] at m u w ⊢
  rw [Rat.div_def] at h
  grind

end Program
end EH26.Slack

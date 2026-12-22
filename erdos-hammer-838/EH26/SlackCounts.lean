module

public import EH26.SlackMachine

/-! Truncation at paired regular tests uses the original number
of trials. There is no factor two in their count. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open EH25.Opt (cap)
variable {X : Type} {C : Nat}

namespace Program
variable (A : Program F X C)

theorem debit (s : State F X) (n : Nat) (f : ∀ {P : Posterior F}, Action P C → Rat)
    (u : Posterior F → Rat) (p : Rat) (nn : ∀ P, 0 ≤ u P)
    (pay : ∀ {P : Posterior F} (B : Action P C), p*f B + B.first.law.mean (fun j =>
      (B.second j).law.mean (fun r => u ((B.second j).after r))) ≤ u P) :
    p*A.machine.meter (beginPair s) (A.record f) (2*n) ≤ u s.1 := by
  induction n generalizing s with
  | zero => rw [Nat.mul_zero,Machine.meter,Rat.mul_zero]; exact nn _
  | succ n ih =>
    rw [Nat.mul_succ,A.paired,Rat.mul_add,← Law.scale]
    apply Rat.le_trans _ (pay (A.action s))
    apply Rat.add_le_add_left.mpr
    apply Registers.mono
    intro j _
    rw [← Law.scale]
    exact Registers.mono _ fun r _ => ih (A.step s j r)

theorem find_bound (s : State F X) (n : Nat) :
    A.machine.meter (beginPair s) (A.record Action.find) (2*n) ≤ 1/limit k d := by
  have p : 0 < limit k d := (Param.heavy_bounds _ _).1
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm]
  apply Rat.le_trans _ (show live s.1 ≤ 1 from bit_le _)
  apply A.debit s n Action.find live _ (fun _ => bit_nn _)
  intro P B
  apply Rat.le_trans _ B.find_bound
  apply Rat.add_le_add_left.mpr
  exact Registers.mono _ fun _ _ => mean_live _

theorem split_bound (s : State F X) (n : Nat) (start : energy s.1 ≤ d) :
    A.machine.meter (beginPair s) (A.record Action.split) (2*n) ≤ Param.dense d := by
  have p := Param.density_pos d
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Param.dense,Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left start (by decide))
  apply A.debit s n Action.split (fun P => 4*energy P) _
    (fun P => Rat.mul_nonneg (by decide) (energy_nn P))
  intro P B
  simp only [Law.scale]
  exact B.split_bound

theorem scan_bound (s : State F X) (n : Nat) :
    A.machine.meter (beginPair s) (A.record Action.scan) (2*n) ≤ Param.sparse (cap k) F.q d := by
  have p := Rat.mul_nonneg (show (0:Rat) ≤ 4 by decide) (Rat.le_of_lt (Param.slope_pos d))
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (F.potential_le s.1.sub) p)
  rw [← Rat.one_mul (A.machine.meter ..)]
  apply A.debit s n Action.scan (fun P => 4*Param.slope d*cone P) _
    (fun P => Rat.mul_nonneg p (cone_nn _))
  intro P B
  simp only [Law.scale,Rat.one_mul]
  apply Rat.le_trans _ B.scan_bound
  apply Rat.add_le_add_left.mpr
  apply Rat.mul_le_mul_of_nonneg_left _ p
  exact Registers.mono _ fun _ _ => mean_cone _

def count (b : State F (Memory F X)) :=
  A.record Action.find b + A.record Action.split b + A.record Action.scan b

theorem rounds (s : State F X) (n : Nat) (start : energy s.1 ≤ d) :
    (A.machine.run (beginPair s) (2*n)).mean (A.machine.tally (beginPair s) A.count) ≤
      Param.rounds (cap k) F.q d := by
  rw [A.machine.measured]
  unfold count Param.rounds
  rw [Machine.meter_add,Machine.meter_add]
  have h := A.find_bound s n
  unfold limit at h
  have := A.split_bound s n start
  have := A.scan_bound s n
  grind

theorem nonnegative (s : State F (Memory F X)) : 0 ≤ A.count s := by
  rcases s with ⟨P,u,_|b⟩
  · change 0 ≤ (A.action (P,u)).totalCost
    cases A.action (P,u) with
    | regular r _ =>
      change 0 ≤ r.findCost + r.splitCost + r.scanCost
      rw [Rule.total_cost]; exact bit_nn _
    | _ => simp only [Action.totalCost,Action.find,Action.split,Action.scan,Action.count]; grind
  change (0:Rat) ≤ 0+0+0; grind

end Program
end EH26.Slack

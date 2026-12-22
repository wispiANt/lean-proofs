module

public import EH26.ObserveCharge
public import EH26.ObserveLaws

/-! Calibration for every selected instant of the actual ordinary path law. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Laws (atom)

namespace Machine
variable (M : Machine F X) (s : State F X) (n : Nat)

def charge (i : Nat) (x : Trace) :=
  (M.turn (M.atTime s x (i/F.q))).price (i%F.q) x.2

theorem conditioned {i} (hi : i/F.q < n) {x}
    (hx : Occurs (M.run s n) x) (f : State F X → Point → Rat) :
    (M.run s n).mean (fun y => if M.history s n i y = M.history s n i x
      then f (M.atTime s y (i/F.q)) y.2 else 0) =
      (M.run s n).mean (cylinder (x.1.take (i/F.q))) *
        (M.atTime s x (i/F.q)).1.avg (f (M.atTime s x (i/F.q))) := by
  have h : (x.1.take (i/F.q)).length = i/F.q := by
    rw [List.length_take,(M.valid hx).1,Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [atTime,← M.posterior s n _ (by rw [h]; omega)]
  apply congr_mean
  intro y hy
  rw [cylinder,h,bit]
  by_cases e : y.1.take (i/F.q) = x.1.take (i/F.q)
  · rw [if_pos ((M.agreement s n hy hx).mpr e),if_pos e,atTime,e,Rat.one_mul]
  rw [if_neg (fun v => e ((M.agreement s n hy hx).mp v)),if_neg e,Rat.zero_mul]

end Machine
end EH26.Observe

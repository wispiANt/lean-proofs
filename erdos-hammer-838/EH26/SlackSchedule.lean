module

public import EH26.SlackCalendar

/-! Calibrated source and actual old register exits for the
paired clock. No exact rational balancing at the input prior. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

variable {C : Nat}
namespace Slots
open Observe.Clock (Targets)
variable (S : Source k d) (G : Provider S.F C) (v : Nat → Rat) (m : Nat)

abbrev tag := (M S G v).Labels (initial S.F) (2*beginAt d m) (calendar S.F m)

def source (a : tag S G v m) :=
  (M S G v).source (initial S.F) (2*beginAt d m) (calendar S.F m) a

def price := (M S G v).charge (initial S.F)

theorem calibrated (a : tag S G v m) :
    (source S G v m a).Calibrated (price S G v) :=
  (clock S G v).calibration (start S.F) _ _ _

theorem count (a : tag S G v m) : (source S G v m a).slots.length = m :=
  List.length_range

def schedule (a : tag S G v m) (u : Targets S.F m v) :
    (source S G v m a).Schedule (price S G v) where
  canonical := by rw [count]; rfl
  post z j := post S G v z (2*beginAt d j)
  fees := fees S G v
  rest := Ledger.U (M S G v) (initial S.F)
  g := Ledger.g (M S G v) (initial S.F)
  target := u.target
  threshold := v
  close := by rw [count]; exact u.close
  increasing := by rw [count]; exact u.inc
  start := by
    intro z _
    rw [beginAt,Nat.zero_mul,Nat.mul_zero,u.first]; rfl
  valid := by
    intro z hz i hi
    rw [count] at hi
    have h : Occurs (law S G v m) z := hz
    have b := (M S G v).label h (2*beginAt d i)
    refine ⟨Posterior.pos _ _ b,unit_atom _ b,?_⟩
    cases i with
    | zero => rw [beginAt,Nat.zero_mul,Nat.mul_zero,u.first]; exact Rat.le_refl
    | succ i => exact reached h hi (u.unit _ hi)
  runs := by
    intro z hz s hs
    rw [count] at hs
    have h : Occurs (law S G v m) z := hz
    have e := run h hs (Param.cutoff d+1) 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,← len_eq] at e
    exact e
  charged := by
    intro z hz
    rw [count,complete (S:=S) (G:=G) (v:=v) (m:=m) hz]; exact Rat.le_refl
  cost := fun z hz => Ledger.encloses (M S G v) (n:=2*beginAt d m) hz

open EH25.Opt (cap)
open Cells.Grid (logL)

def SideBudget :=
  (M S G v).meter (initial S.F) ((clock S G v).record Action.sideCost) (2*beginAt d m) ≤
    2*((C:Rat)*logL d + (d:Rat)*Param.trunc (cap k) S.F.q d)

theorem gain (extra : SideBudget S G v m) :
    (law S G v m).mean (fun z => (Ledger.g (M S G v) (initial S.F) z:Rat)) ≤
      4*Param.gain (cap k) (C+2) S.F.q d :=
  (clock S G v).gain (start S.F) (beginAt d m) (energy_start S) extra

end Slots
end EH26.Slack

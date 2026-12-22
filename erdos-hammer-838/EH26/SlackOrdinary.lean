module

public import EH26.SlackLabels

/-! Ordinary extraction from the paired clock and a tape. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open EH25.Opt (cap)
open Laws.Clock (targets threshold)
namespace Slots
variable {K C G Z : Nat} {ρ : Rat} (S : Band.Source k d)
    (g : Provider S.F C) (l : Laws.Source.Tape Observe.Trace k d K ((k-1)*Z))

theorem gain_bound (v : Nat → Rat) (m : Nat) (h : SideBudget S g v m) :
    (law S g v m).mean (fun x => (Ledger.g (M S g v) (initial S.F) x:Rat)) ≤
      10*Param.gain (cap k) (C+2) S.F.q d + 2 := by
  have u := gain S g v m h
  have p : 0 ≤ (law S g v m).mean (fun x => (Ledger.g (M S g v) (initial S.F) x:Rat)) := by
    rw [← (law S g v m).constant 0]
    apply Registers.mono
    exact fun _ _ => Rat.natCast_nonneg
  grind

def ordinary (hk : 8 ≤ k) (hz : 0 < Z) (p : 0 < ρ) (hg : 0 < G) (fit : G ≤ S.F.q)
    (h : SideBudget S g (threshold S hz) ((k-1)*Z)) :
    Laws.Ordinary S ρ G Z K (C+2) where
  X := Observe.Trace
  s := source S g (threshold S hz) _ (labels S g _ l)
  source := rfl
  hd := Observe.hd S
  hz := hz
  small := by
    have e := S.F.small
    have r : S.F.q*2 ≤ S.F.q*EH25.Opt.mBase k*EH25.Opt.mBase k := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (show 2 ≤ EH25.Opt.mBase k by unfold EH25.Opt.mBase; omega)
        (Nat.le_mul_of_pos_right _ (by unfold EH25.Opt.mBase; omega))
    change S.F.q ≤ d
    omega
  hours := rfl
  many := Nat.mul_pos (by omega) hz
  pos := p
  groups := hg
  fit := fit
  D := price S g (threshold S hz)
  calibrated := calibrated S g (threshold S hz) _ (labels S g _ l)
  a := schedule _ _ _ _ _ (targets S hz hk)
  target := by intros; rfl
  gain := gain_bound S g _ _ h
  tape := l
  spelling := spelling ..

end Slots
end EH26.Slack

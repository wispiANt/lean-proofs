module

public import EH26.LaterRisk

/-! Closure of the later-slot comparison in the reduction. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process Laws Laws.Source EH25.Geo
open Packets
open EH25.Opt (cap)
open Cells.Scale (dyad cost width)
open scoped Classical
variable {k d C G Z a : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (g : Slack.Provider S.F C) (w : (base g hz).Sample)
    (h : Ready k G d hz) (p : 0 < ρ)

open Geo.Words.Game.Marker (volume)

theorem later (u : ρ ≤ 1) : Packets.Later g w h p (budget (cap k)) := by
  intro a pos ha
  apply Rat.le_trans (risk g w h p ha pos u)
  rw [Packets.factor,Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg (Rat.le_of_lt (Cells.Scale.pos _)))
  apply Rat.mul_le_mul_of_nonneg_right _ (risk_nn ..)
  apply Rat.natCast_le_natCast.mpr
  rw [Cells.Scale.volume_eq]
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (Nat.pow_pos (by decide))))

theorem i20 : Packets.I20 := by
  intro k _ ρ p u G Z _ hz
  refine ⟨budget (cap k),0,?_⟩
  intro d _ S _
  let g := Analytic.paired S.F Z
  obtain ⟨w⟩ := (base g hz).exists_sample
  exact ⟨w,fun h => later g w h p u⟩

theorem passive : Analytic.Passive :=
  Analytic.of_local (Packets.local_bound (Packets.comparison i20))

theorem inputs : Slack.Inputs := Analytic.inputs passive

theorem lift : Joint.Lift := Packets.via_i20 i20

end EH26.Later

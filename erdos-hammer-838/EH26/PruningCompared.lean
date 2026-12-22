module

public import EH26.PruningShelf

/-! A sufficient finite comparison at just one slot at a time. This
uses the old conditional draw, and allows the change-of-law cost
from earlier registers. The comparison itself is an input. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Cells.Grid (vectors largest)
open Slack.Slots
open Observe (beginAt)
open scoped Classical
variable {k d C G Z i a b : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (g : Slack.Provider S.F C)
open Geo.Words.Game Geo.Words.Game.Marker
variable (w : (base g hz).Sample)
variable (h : Ready k G d hz) (p : 0 < ρ)
open Dense (charge Layout Album)
open Cells.Scale (dyad cost width bits)

def amount (a : Nat) :=
  charge (Dense.Layout.trees (s:=(blueprint g w h).pairedRun g) w) (alarm g w h p a)

def factor (K B r a J : Nat) :=
  dyad (2*cost K B r a)^B * ((J*(volume (width K B r) a)^B:Nat):Rat)

def Compared (J : Nat) :=
  ∀ a, ∀ ha : a < (k-1)*Z, ρ^(cap k) * amount g w h p a ≤
    factor (system k G hz).K (cap k) (scale k G d hz) a J * reference g w h ha

theorem at_slot {J : Nat} (e : Compared g w h p J) (ha : a < (k-1)*Z) :
    ρ^(cap k) * amount g w h p a ≤
      (J:Rat)*(menu k G hz).rules.length*(vectors (cap k) d:Rat)*Marker.precision (scale k G d hz) := by
  have bound := e a ha
  rw [factor,Rat.mul_assoc] at bound
  apply Rat.le_trans bound
  apply Rat.le_trans _ (Cells.Scale.transfer (system k G hz).K (cap k) (scale k G d hz) a
    J (vectors (cap k) d) (menu k G hz).rules.length)
  exact Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left (old_bound g w h ha) Rat.natCast_nonneg)
    (Rat.pow_nonneg (Rat.le_of_lt (Cells.Scale.pos _)))

theorem combined {J : Nat} (e : Compared g w h p J) (hg : 0 < G) :
    ρ^(cap k) * charge (Dense.Layout.trees (s:=(blueprint g w h).pairedRun g) w)
      (((blueprint g w h).pairedLayout g).varies w
      ((blueprint g w h).guard g (busy g hz)) p) ≤
      (((k-1)*Z:Nat):Rat) * ((J:Rat)*(menu k G hz).rules.length*(vectors (cap k) d:Rat)*
        Marker.precision (scale k G d hz)) := by
  let V := blueprint g w h
  have q := union_mean (Dense.Layout.trees (s:=V.pairedRun g) w) (List.range ((k-1)*Z))
    (alarm g w h p) ((V.pairedLayout g).varies w (V.guard g (busy g hz)) p) (by
      intro T _ f
      obtain ⟨a,ha,r⟩ := locate g w h p hg f
      exact ⟨a,List.mem_range.mpr ha,r⟩) (amount g w h p) (fun _ _ => Rat.le_refl)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left q (Rat.pow_nonneg (Rat.le_of_lt p)))
  rw [← total_mul]
  have m := total_le (List.range ((k-1)*Z)) _ _ (fun a ha => at_slot g w h p e (List.mem_range.mp ha))
  rw [total_const,List.length_range] at m
  exact m

end EH26.Packets

module

public import EH26.PruningCompared

/-! No loss budget remains in the comparison hypothesis. All rates
here are uniform over the original auxiliary census. -/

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

theorem busy_bound {ε : Rat}
    (e : ((2*beginAt d ((k-1)*Z):Nat):Rat) ≤ S.F.q*(Cells.Grid.active d:Rat)*ε) :
    charge (Dense.Album.paths (s:=base g hz) w) (busy g hz) ≤ ε := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (Rat.natCast_pos.mpr S.F.many)
    (Rat.natCast_pos.mpr (show 0 < Cells.Grid.active d from
      Nat.pow_pos (by unfold Cells.Grid.logL; omega))))
  exact Rat.le_trans (expenses w (visit g hz) _ _) e

private theorem reassemble {a b c x y z : Rat} (small : a*b*c*y ≤ z)
    (rate : 0 ≤ a*b*c) (unit : x ≤ y) :
    a*(b*c*x) ≤ z := by
  rw [← Rat.mul_assoc,← Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left unit rate) small

theorem cheap (k G J : Nat) (hg : 0 < G) (hz : 0 < Z) (p : 0 < ρ)
    {ε : Rat} (pos : 0 < ε) :
    Param.Eventually fun d => ∃ h : Ready k G d hz,
      ∀ S : Band.Source k d, ∀ C, ∀ g : Slack.Provider S.F C, ∀ w : (base g hz).Sample,
        Compared g w h p J → (blueprint g w h).passiveLoss g p w (busy g hz) ≤ ε := by
  let n := (k-1)*Z
  let B := cap k
  let M := (menu k G hz).rules.length
  let K := (system k G hz).K
  have half := Param.quotient_pos pos (by decide : (0:Rat) < 2)
  have r := Rat.pow_pos (n:=B) p
  obtain ⟨t,m⟩ := Cells.small_precision ((n:Rat)*J*M) _ (Rat.mul_pos r half)
  obtain ⟨D,u⟩ := Cells.Grid.eventual K B n B t
  obtain ⟨E,v⟩ := expenses_rate k n half
  refine ⟨D+E,fun d hd => ?_⟩
  obtain ⟨_,q,y,_,_,l⟩ := u d (by omega)
  let h : Ready k G d hz := ⟨y,q⟩
  refine ⟨h,fun S C g w e => ?_⟩
  have a := busy_bound g w (v d (by omega) S)
  let V := blueprint g w h
  have b : charge (Dense.Layout.trees (s:=V.pairedRun g) w)
      ((V.pairedLayout g).varies w (V.guard g (busy g hz)) p) ≤ ε/2 := by
    apply Rat.le_of_mul_le_mul_left _ r
    apply Rat.le_trans (combined g w h p e hg)
    rw [Rat.mul_assoc _ (vectors (cap k) d:Rat)]
    exact reassemble m (Rat.mul_nonneg
      (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg)
      (l _ (Nat.le_refl _))
  have halved : ε/2+ε/2 = ε := by
    have : ε/2*2 = ε := Rat.div_mul_cancel (by decide)
    grind
  have f {x y : Rat} (a : x ≤ ε/2) (b : y ≤ ε/2) : x+y ≤ ε := by grind
  exact f a b

end EH26.Packets

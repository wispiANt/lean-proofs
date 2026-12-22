module

public import EH26.PruningFirst

/-! Remaining change of law only at later slots. Both laws, the
register plan, the path pruning and the two events are fixed. -/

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

def Later (J : Nat) :=
  ∀ a, 0 < a → a < (k-1)*Z → ρ^(cap k) * amount g w h p a ≤
    factor (system k G hz).K (cap k) (scale k G d hz) a (J+1) * oldRisk g w h a

theorem first_factor (K B r J : Nat) : 1 ≤ factor K B r 0 (J+1) := by
  have m := Rat.natCast_le_natCast.mpr (show 1 ≤ J+1 by omega)
  rw [Rat.natCast_ofNat] at m
  rw [factor,Marker.volume,Nat.one_pow,Nat.mul_one,cost,Cells.Scale.weight,Nat.mul_zero,
    Nat.mul_zero,dyad,Nat.pow_zero,← Rat.natCast_pow,Nat.one_pow,Rat.natCast_ofNat,Rat.one_mul]
  exact m

theorem via_later {J : Nat} (u : ρ ≤ 1) (m : Later g w h p J) : Compared g w h p (J+1) := by
  intro a ha
  have f : 0 ≤ factor (system k G hz).K (cap k) (scale k G d hz) a (J+1) :=
    Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt (Cells.Scale.pos _))) Rat.natCast_nonneg
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (earlier_bound g w h ha) f)
  cases a with
  | succ a => exact m _ (Nat.succ_pos a) ha
  | zero =>
    apply Rat.le_trans (first_slot g w h p ha u)
    have r := Rat.mul_le_mul_of_nonneg_right
      (first_factor (system k G hz).K (cap k) (scale k G d hz) J) (risk_nn g w h 0)
    rwa [Rat.one_mul] at r

def I20 := ∀ k, 100 ≤ k → ∀ ρ : Rat, ∀ p : 0 < ρ, ρ ≤ 1 →
  ∀ G Z : Nat, 0 < G → ∀ hz : 0 < Z, ∃ J, Param.Eventually fun d =>
    ∀ S : Band.Source k d, G ≤ S.F.q →
      let g := Analytic.paired S.F Z
      ∃ w : (base g hz).Sample, ∀ h : Ready k G d hz, Later g w h p J

theorem comparison (m : I20) : Transfer := by
  intro k hk ρ p u G Z hg hz
  obtain ⟨J,f⟩ := m k hk ρ p u G Z hg hz
  refine ⟨J+1,?_⟩
  apply f.map
  intro d e S ok
  obtain ⟨w,t⟩ := e S ok
  exact ⟨w,fun h => via_later _ w h p u (t h)⟩

theorem via_i20 (m : I20) : Joint.Lift := Packets.lift (comparison m)

end EH26.Packets

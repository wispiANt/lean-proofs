module

public import EH26.PruningOld

/-! At the initial entrance there are no earlier marker records.
The path marginal alone suffices for the change of law. -/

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
open Registers.Process
open Dense.Early (pre End last_key)
open Dense (visible)
attribute [local instance] key_decidable


def first (x : Row) :=
  if live g hz 0 (prior d 0 x.1.1) x.2 then score g w h 0 [] x.1.1 else 0

theorem first_nn (x : Row) : 0 ≤ first g w h x := by
  unfold first
  split
  · exact flag_nn _
  exact Rat.le_refl

theorem first_risk :
    oldRisk g w h 0 = (empirical ((base g hz).mixed w).ys ((base g hz).mixed w).pos).mean
      (first g w h) := by
  change (old g w).trees.mean (fun T => T.mean (first g w h)) = _
  rw [Process.marginal,old,Source.tree,compiled]

theorem first_price (ha : 0 < (k-1)*Z) : ρ*amount g w h p 0 ≤ oldRisk g w h 0 := by
  let V := blueprint g w h
  let s := V.pairedRun g
  have r : oldRisk g w h 0 =
      (Dense.Layout.trees (s:=s) w).mean (fun T => T.mean (first g w h)) := by
    rw [first_risk]; erw [Dense.Layout.trees,Process.marginal,Source.tree,compiled]; rfl
  rw [r,amount,Dense.charge,← Law.scale]
  apply Registers.mono
  intro T ht
  by_cases u : alarm g w h p 0 T = true
  · obtain ⟨x,⟨r,m⟩,er,f⟩ := of_decide_eq_true u
    have s : ρ ≤ r := (prune g w h p).retained_mass ht m er
    have t := V.screened g p w (busy g hz) er
    have a := at_atom m (first g w h) (first_nn g w h)
    have e : first g w h x = 1 := by
      rw [first,if_pos (enabled g ha t.2.2)]
      exact flag_hit f
    rw [e,Rat.mul_one] at a
    rw [flag,if_pos u,Rat.mul_one]
    exact Rat.le_trans s a
  rw [flag,if_neg u,Rat.mul_zero]
  conv => lhs; rw [← T.constant 0]
  exact Registers.mono _ (fun _ _ => first_nn g w h _)

theorem risk_nn (a : Nat) : 0 ≤ oldRisk g w h a := by
  conv => lhs; rw [← (old g w).trees.constant 0]
  apply Registers.mono
  intro T _
  conv => lhs; rw [← T.constant 0]
  apply Registers.mono
  intro x _
  change 0 ≤ hit g w h a (T,x)
  unfold hit
  split
  · exact flag_nn _
  exact Rat.le_refl

theorem power (p : 0 < ρ) (u : ρ ≤ 1) {n : Nat} (l : 1 ≤ n) : ρ^n ≤ ρ := by
  have m (i : Nat) : ρ^i ≤ 1 := by
    induction i with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ i ih =>
      rw [Rat.pow_succ]
      have t := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt p)
      rw [Rat.one_mul] at t
      exact Rat.le_trans t u
  rw [← Nat.sub_add_cancel l,Rat.pow_succ]
  have t := Rat.mul_le_mul_of_nonneg_right (m (n-1)) (Rat.le_of_lt p)
  rwa [Rat.one_mul] at t

theorem first_slot (ha : 0 < (k-1)*Z) (u : ρ ≤ 1) :
    ρ^(cap k)*amount g w h p 0 ≤ oldRisk g w h 0 := by
  apply Rat.le_trans _ (first_price g w h p ha)
  apply Rat.mul_le_mul_of_nonneg_right (power p u (EH25.Opt.cap_pos _))
  let L := Dense.Layout.trees (s:=(blueprint g w h).pairedRun g) w
  conv => lhs; rw [← L.constant 0]
  exact Registers.mono L (fun _ _ => flag_nonneg _)

end EH26.Packets

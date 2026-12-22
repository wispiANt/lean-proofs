module

public import EH26.PruningExposure

/-! Conditional resampling inequality including the active-count
test. Past triangles are used only through set membership. -/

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

def score (a : Nat) (l : Cells.Pool) (x : Observe.Trace) := flagOf (volatile g w h a l x)

theorem by_set (l m : Cells.Pool) (e : ∀ U, U ∈ l ↔ U ∈ m) :
    score g w h a l = score g w h a m := by
  funext x
  simp only [score,volatile,Cells.Covered,Cells.available,e]

def hit (a : Nat) (z : Outcome) :=
  if live g hz a (key g w a z).1 (key g w a z).2.1
    then score g w h a (pool g hz a z.1) z.2.1.1 else 0

def redraw (a : Nat) (z : Outcome) :=
  if live g hz a (key g w a z).1 (key g w a z).2.1 then
    (conditioned (coupled g w) (key g w a) (key g w a z)).mean
      (fun v => score g w h a (pool g hz a v.1) z.2.1.1)
  else 0

theorem swap_key (ha : a < (k-1)*Z) (y : Key) :
    (coupled g w).mean (fun z => if key g w a z = y then hit g w h a z else 0) ≤
    (coupled g w).mean (fun z => if key g w a z = y then redraw g w h a z else 0) := by
  let D := coupled g w
  let q := key g w a
  let f (z u : Outcome) := score g w h a (pool g hz a z.1) u.2.1.1
  let E := conditioned D q y
  by_cases b : live g hz a y.1 y.2.1 = true
  · have l : D.mean (fun z => if q z = y then hit g w h a z else 0) =
        D.mean (fun z => if q z = y then f z z else 0) := by
      apply Cells.mean_congr
      intro z _
      unfold q hit
      split
      · rename_i e
        rw [e,if_pos b]
      rfl
    have r : D.mean (fun z => if q z = y then redraw g w h a z else 0) =
        D.mean (fun z => if q z = y then E.mean (f z) else 0) := by
      unfold E
      rw [flip]
      apply Cells.mean_congr
      intro z _
      unfold q redraw
      split
      · rename_i e
        rw [e,if_pos b]
      rfl
    rw [l,r]
    apply diff_zero
    rw [← dist_diff]
    apply Rat.le_trans _ (expose g w (score g w h a) (by_set g w h) ha b)
    apply D.mono
    intro z _
    change (if q z = y then f z z else 0) + -1*(if q z = y then E.mean (f z) else 0) ≤
      (if q z = y then f z z + -1*E.mean (f z) else 0)
    split <;> simp [Rat.le_refl,Rat.zero_add]
  apply D.mono
  intro z _
  unfold hit redraw
  split
  · rename_i e
    rw [e,if_neg b,if_neg b]; exact Rat.le_refl
  exact Rat.le_refl

theorem resample (ha : a < (k-1)*Z) :
    (coupled g w).mean (hit g w h a) ≤ (coupled g w).mean (redraw g w h a) := by
  rw [← whole (coupled g w) (key g w a) (hit g w h a),
    ← whole (coupled g w) (key g w a) (redraw g w h a)]
  exact total_le _ _ _ fun y _ => swap_key g w h ha y

end EH26.Packets

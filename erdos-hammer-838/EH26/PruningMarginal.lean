module

public import EH26.PruningSwap

/-! Exact projection of the distinguished path onto the ordinary
trajectory and uniform band, with its one-band consequence. -/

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

abbrev coupled := pairLaw (old g w).trees
abbrev Key := List Nat × Nat × (Nat × Nat)
local instance (priority := high) key_decidable (x y : Key) : Decidable (x = y) := Classical.propDecidable _
def index (a b : Nat) (x : Observe.Trace) : Key :=
  (prior d a x,b,known g w a x b)

def bands (q : Nat) (pos : 0 < q) :=
  Cells.uniform (List.range q) (by rw [List.length_range]; exact pos)

theorem marginal (f : Observe.Trace → Nat → Rat) :
    (coupled g w).mean (fun z => f z.2.1.1 z.2.2) =
      (base g hz).L.mean (fun x => (bands S.F.q S.F.many).mean (f x)) := by
  rw [coupled,joint (old g w).trees (fun _ y => f y.1.1 y.2),Process.marginal,old,Source.tree,compiled,
    ← w.marginal,empirical_mean,empirical_mean]
  change ((grid w.xs (List.range S.F.q) Prod.mk).length:Rat)⁻¹ *
    total (grid w.xs (List.range S.F.q) Prod.mk) (fun y => f y.1.1 y.2) = _
  rw [grid_len,grid_sum]
  simp only [bands,Cells.uniform,Dist.mean,total_mul,Rat.natCast_mul]
  rw [← Rat.mul_assoc]
  have p := Rat.natCast_pos.mpr w.pos
  have q := Rat.natCast_pos.mpr (show 0 < (List.range S.F.q).length by
    rw [List.length_range]; exact S.F.many)
  congr 1
  apply mul_cancel_p _ (Rat.mul_pos p q)
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.mul_pos p q))]
  rw [show (w.xs.length:Rat)⁻¹ * ((List.range S.F.q).length:Rat)⁻¹ *
      ((w.xs.length:Rat) * ((List.range S.F.q).length:Rat)) =
      ((w.xs.length:Rat)⁻¹*w.xs.length)*(((List.range S.F.q).length:Rat)⁻¹*(List.range S.F.q).length)
      by grind, Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.inv_mul_cancel _ (Rat.ne_of_gt q)]
  rw [Rat.mul_one]

theorem one_band {q : Nat} {pos : 0 < q} (hb : b < q) (f : Nat → Rat) :
    (bands q pos).mean (fun j => if j = b then f j else 0) = (q:Rat)⁻¹ * f b := by
  have r (js : List Nat) (nd : js.Nodup) (h : b ∈ js) :
      total js (fun j => if j = b then f j else 0) = f b := by
    induction js with
    | nil => contradiction
    | cons t ts ih =>
      obtain ⟨n,u⟩ := List.nodup_cons.mp nd
      rw [total]
      rcases List.mem_cons.mp h with h|h
      · subst t
        have l := total_eq ts (fun j => if j = b then f j else 0) (fun _ => 0)
          (fun j hj => if_neg (fun e : j = b => n (e ▸ hj)))
        rw [l,total_const,if_pos rfl,Rat.mul_zero,Rat.add_zero]
      rw [if_neg (show t ≠ b from fun e => n (e.symm ▸ h)),ih u h,Rat.zero_add]
  simp only [bands,Dist.mean,Cells.uniform,List.length_range,total_mul]
  rw [r _ List.nodup_range (List.mem_range.mpr hb)]

theorem center {a : Nat} {y : Key} (hb : y.2.1 < S.F.q) (f : Observe.Trace → Rat) :
    let c := (conditioned (coupled g w) (key g w a) y).mean (fun z => f z.2.1.1)
    (base g hz).L.mean (fun x => if index g w a y.2.1 x = y then f x + -1*c else 0) = 0 := by
  intro c
  let r x := f x + -1*c
  have m₁ := conditional_mean (coupled g w) (key g w a) y (fun z => r z.2.1.1)
  have m := m₁.trans (marginal g w (fun x b => if index g w a b x = y then r x else 0))
  have u : (conditioned (coupled g w) (key g w a) y).mean (fun z => r z.2.1.1) = 0 := by
    rw [show (fun z : Outcome => r z.2.1.1) =
      (fun z => f z.2.1.1 + -1*c) from rfl,Dist.add,Dist.constant]
    change c + -1*c = 0
    grind
  rw [u,Rat.mul_zero] at m
  have e (x) : (bands S.F.q S.F.many).mean (fun b => if index g w a b x = y then r x else 0) =
      (S.F.q:Rat)⁻¹ * (if index g w a y.2.1 x = y then r x else 0) := by
    rw [← one_band (pos:=S.F.many) hb (fun b => if index g w a b x = y then r x else 0)]
    apply Cells.mean_congr
    intro b _
    by_cases v : b = y.2.1
    · rw [if_pos v]
    have t : index g w a b x ≠ y := fun u => v (congrArg (fun z : Key => z.2.1) u)
    rw [if_neg v,if_neg t]
  simp only [e,Law.scale] at m
  have j := congrArg (fun z : Rat => (S.F.q:Rat)*z) m
  rw [Rat.mul_zero,← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt
    (Rat.natCast_pos.mpr S.F.many)),Rat.one_mul] at j
  exact j.symm

end EH26.Packets

module

public import EH26.LawsPrices
public import EH26.ObserveQuality
public import EH26.ObserveStart

/-! The final force test pays only on paths surviving the cutoff. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap mBase)
open Cells.Grid (logL)

theorem hd (S : Source k d) : 0 < d :=
  Nat.le_trans (show 1 ≤ 16 by decide) (ready (m:=mBase k) (Nat.le_max_left ..) S.big).1

theorem force_fee (S : Source k d) (P : Posterior S.F) :
    fee (Stage.plain P id) ≤ 2*(d:Rat)*live P := by
  by_cases e : 1 < P.xs.length
  · have a := alphabet P id P.xs (fun _ h => h) d
      (Nat.le_trans P.sub.length_le (Nat.le_of_succ_le S.labels))
    have v := Rat.natCast_le_natCast.mpr (show 1 ≤ d from hd S)
    rw [Rat.natCast_ofNat] at v
    rw [live,bit_yes e]; grind
  have b : ∀ x ∈ P.xs, ∀ y ∈ P.xs, id x = id y := by
    generalize P.xs = xs at *
    match xs with
    | [] | [_] => simp
    | _::_::_ => simp at e
  rw [no_fee P id b,live,bit_no e,Rat.mul_zero]; exact Rat.le_refl

end EH26.Observe

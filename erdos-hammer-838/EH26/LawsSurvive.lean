module

public import EH26.LawsLedger

/-! The register's removed mass and the surviving census are computed
from the actual path tests, including whole-tree rejection. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
open EH25.Opt.Log
variable {X : Type}

def alive (p : Pruning X) (T : Law X) (xs : List X) :=
  if p.reject T then [] else xs.filter fun x => !(p.erase x)

theorem alive_sub (p : Pruning X) (T : Law X) (xs : List X) :
    (alive p T xs).Sublist xs := by
  unfold alive
  split
  · exact List.nil_sublist _
  · exact List.filter_sublist

theorem remaining {T : Law X} {xs : List X} (h : Counted T xs id) (p : Pruning X) :
    (1-p.removed T)*xs.length = (alive p T xs).length := by
  rw [Pruning.removed,alive]
  split
  · simp; grind
  · have e := h.actual (fun x => flag (p.erase x))
    have u := split_total xs p.erase (fun _ => 1)
    simp only [total_const,Rat.mul_one] at u
    have a : total xs (fun x => flag (p.erase x)) =
        ((xs.filter p.erase).length:Rat) := indicator xs p.erase
    simp only [id_eq,a] at e
    grind

theorem lost {T : Law X} {xs : List X} (h : Counted T xs id) (p : Pruning X) :
    0 ≤ p.removed T := by
  have u := Rat.natCast_le_natCast.mpr (alive_sub p T xs).length_le
  have e := remaining h p
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr h.positive)
  grind

def reported (p : Pruning X) (T : Law X) (xs : List X) :=
  if (alive p T xs).length = 0 then xs.take 1 else alive p T xs

theorem report_sub (p : Pruning X) (T : Law X) (xs : List X) :
    (reported p T xs).Sublist xs := by
  unfold reported
  split
  · exact List.take_sublist ..
  · exact alive_sub ..

theorem report_pos {T : Law X} {xs : List X} (h : Counted T xs id) (p : Pruning X) :
    0 < (reported p T xs).length := by
  unfold reported
  split
  · rw [List.length_take]; have := h.positive; omega
  · rename_i e; omega

theorem report_law {T : Law X} {xs : List X} (h : Counted T xs id) (p : Pruning X)
    (a : X → Nat) (j : Nat) :
    (1-p.removed T)*law (reported p T xs) a j ≤ law xs a j := by
  have u : (1-p.removed T)*xs.length ≤ (reported p T xs).length := by
    rw [remaining h p,reported]
    split
    · rename_i e
      rw [e,Rat.natCast_ofNat]; exact Rat.natCast_nonneg
    · exact Rat.le_refl
  let ys := reported p T xs
  have e := Rat.mul_le_mul_of_nonneg_right u (law_range ys a (report_pos h p) j).1
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr h.positive)
  have t : (ys.length:Rat)*law ys a j = freq ys a j := by
    rw [Rat.mul_comm,law,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (report_pos h p)))]
  have b := Rat.natCast_le_natCast.mpr ((report_sub p T xs).filter
    (fun x => decide (a x = j))).length_le
  have f : freq ys a j ≤ freq xs a j := by rw [freq_len,freq_len]; exact b
  rw [Rat.mul_assoc,Rat.mul_comm _ (xs.length:Rat),← Rat.mul_assoc]
  exact Rat.le_trans e (by
    rw [t,law,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr h.positive))]
    exact f)

end EH26.Laws

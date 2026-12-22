module

public import EH26.FrameProtect
public import Erdos838.Sweep

/-! Bounded simultaneous earlier-column tests. One shape for all
diagonal tests in a color, one shape per ordered pair off the diagonal.
No bound on the number of answers occurs in the number of shapes. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std Erdos838.Sweep

variable {C : Type}

abbrev Slot (d : Nat) := Option (Fin d × Fin d)
abbrev Shape (dim : C → Nat) := (c : C) × Slot (dim c)

def slots (d : Nat) : List (Slot d) :=
  let rows := List.finRange d
  none :: rows.flatMap fun r => (rows.erase r).map fun s => some (r,s)

theorem slots_off {d : Nat} (r s : Fin d) (ne : s ≠ r) : some (r,s) ∈ slots d :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,by simp [List.finRange],
    List.mem_map.mpr ⟨s,(List.mem_erase_of_ne ne).mpr (by simp [List.finRange]),rfl⟩⟩)

theorem slots_length (d : Nat) : (slots d).length = 1 + d * (d-1) := by
  have count (xs : List (Fin d)) :
      (xs.flatMap fun r => ((List.finRange d).erase r).map fun s =>
        some (r,s)).length = xs.length * (d-1) := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      have mem : r ∈ List.finRange d := by simp [List.finRange]
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_erase_of_mem mem,
        List.length_finRange,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  simp [slots,count,Nat.add_comm]

def shapes (dim : C → Nat) (cs : List C) : List (Shape dim) :=
  cs.flatMap fun c => (slots (dim c)).map fun p => ⟨c,p⟩

def bound (dim : C → Nat) (cs : List C) : Nat :=
  (cs.map (fun c => 1 + dim c * (dim c - 1))).sum

theorem shape_count (dim : C → Nat) (cs : List C) :
    (shapes dim cs).length = bound dim cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold shapes bound at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,slots_length,List.map_cons,
      List.sum_cons,ih]

end EH26.Frame

module

public import EH26.Side75

/-! Read a script on any array through one integer row. The row
does not depend on the group, so a single joint copy transfers the
equality of two scripts from the original data to the homogeneous array. -/

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Transfer75
open Std Lean.Grind Linear Describe60 Entries75 Side75 Trajectory Joint55 Column67
open scoped Classical

section transfer
variable {G H C : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]
  {c : Index → C} {K : List G} {v : Index → List G} {D : List H} {w : Index → List H}

theorem Shown.sorted {n : Nat} {color : Nat → C} {f : Nat → Index} (h : Shown c n color f) :
    Increasing ((List.range n).map f) := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp_of_mem fun {i j} _ hj lt => h.inc i j lt (List.mem_range.mp hj)

end transfer

end EH26.Frame.Transfer75

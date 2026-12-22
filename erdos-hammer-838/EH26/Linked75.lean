module

public import EH26.Column67Signs
public import EH26.Leading66
public import EH26.Truth70

/-! Read one integer row at two lists for every symbol, one in the
formal group and one in the homogeneous array. Two elements are linked if
a positive multiple of each comes from the same rows. If every row has one
sign at both, linked lists have the same linear type. -/

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Linked75
open Std Lean.Grind Linear Describe60 Column67 MixedForms66
open scoped Classical
variable {J M G : Type} [IntModule M] [IntModule G]

variable {js : List J} {V : J → List M} {W : J → List G} {φ ψ : M} {g h : G}

variable [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
  [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

theorem negative {x : M} {y : G} (h : polarity x = polarity y) : x < 0 ↔ y < 0 := by
  unfold polarity at h
  split at h <;> split at h <;> grind

end EH26.Frame.Linked75

module

public import EH26.ValuedWord

/-! From mixed words to the word obligations of the positive search.
There is no bound on word length among the inputs of the checker. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Indexed
open EH25.SweepCodes
variable {A B C : Type} [DecidableEq C]

theorem fin_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩

end Indexed
end EH26.Valued

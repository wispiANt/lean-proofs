module

public import BM.Statement
public import BM.CompileCheck

@[expose] public section

/-! Enumerate the bounded numbers of common and repeated names. -/
namespace BM.Compile
open Lean.Grind Std EH26.Frame BM.Scale

variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  {v : Valuation F G}

theorem search_iff (h : EH26.Valued.Laws v) (d k : Nat) (ps : List Test) :
    search d k ps = true ↔
    ∃ c ≤ ps.length, ∃ r ≤ (ps.flatMap Test.each).length, Certificate G c r d k ps := by
  simp only [search,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,correct h]

end BM.Compile

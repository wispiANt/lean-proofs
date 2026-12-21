module

public import BM.Statement
public import BM.CompileSearch
public import BM.CompileThin
public import BM.ScaleSound

@[expose] public section

/-! Execute the full finite search for a local mixed test and a finite
family of tuple branches. Necessity is isolated at the scale step. -/
namespace BM.Compile
open Lean.Grind Std EH26.Frame EH26.Sweep.Scalar BM.Scale BM.Joint

variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  {v : Valuation F G}

theorem search_sound (h : EH26.Valued.Laws v) (d k : Nat) (ps : List Test)
    (accept : search d k ps = true) : ∀ m, Feasible G d k ps m := by
  obtain ⟨_,_,_,_,cert⟩ := (search_iff h d k ps).mp accept
  exact Scale.sound h.div h.nz cert

theorem run_sound (h : EH26.Valued.Laws v) (n k : Nat)
    (p : EH26.Valued.Formula) (extra : List Term) (opts : Options)
    (accept : run n k p extra opts = true) :
    Often (WithFields n p extra (tests k opts) v) := by
  obtain ⟨ps,hp,a⟩ := List.any_eq_true.mp accept
  exact (generated_iff n k p extra opts h).mpr ⟨ps,hp,search_sound h _ _ ps a⟩

theorem run_complete (h : EH26.Valued.Laws v) (n k : Nat)
    (p : EH26.Valued.Formula) (extra : List Term) (opts : Options)
    (necessary : ∀ d k ps, (∀ m, Feasible G d k ps m) →
      ∃ c ≤ ps.length, ∃ r ≤ (ps.flatMap Test.each).length, Certificate G c r d k ps)
    (often : Often (WithFields n p extra (tests k opts) v)) :
    run n k p extra opts = true := by
  obtain ⟨ps,hp,a⟩ := (generated_iff n k p extra opts h).mp often
  exact List.any_eq_true.mpr ⟨ps,hp,(search_iff h _ _ ps).mpr (necessary _ _ ps a)⟩

end BM.Compile

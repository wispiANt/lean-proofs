module

public import EH26.Round62

/-! Prescribed boundaries for compiled passes.

Round62.compiled lets the template data of a pass depend on the incoming
semantic marks, which live in the ultrapower value group. A finite
certificate cannot read them. Here each boundary carries a prescription
of marks as a function of the colors alone. Every
step works with one prescribed match on the current provisional word.

The per-state hypothesis of Round62.compiled is replaced by three
statements about colors only: the template data checks, agreement of
the prescription with the template marks at the seed word, and
agreement of the recipe output with the next prescription on every
legal reply. No ultrapower object enters these statements. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Boundary63
open Std Lean.Grind Trajectory Linear Cert50 Syntax60 Pass62
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Boundary60 (Agree)

section
variable {G H K : Type} [IntModule G] [IntModule H] [IntModule K]
  [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]
  [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedAdd K]

theorem trans {a : Marks G} {b : Marks H} {c : Marks K}
    (h : Agree a b) (k : Agree b c) : Agree a c :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

end

/-- The boundary relation determined by a prescription on colors. -/
def Prescribed {A H : Type} [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H]
    [OrderedAdd H] (G : Type) [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] (P : (Nat → A) → Marks H) : (Nat → A) → Marks G → Prop :=
  fun a ms => Agree ms (P a)

variable {A B I M H H' : Type} [DecidableEq B] (C : Cert A B) (U : Ultra I) {n : Nat} (hn : 0 < n)
  [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
  [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]
  [IntModule H'] [LE H'] [LT H'] [LawfulOrderLT H'] [IsLinearOrder H'] [OrderedAdd H']
  {G G' : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [IntModule G'] [LE G'] [LT G'] [LawfulOrderLT G'] [IsLinearOrder G'] [OrderedAdd G']
  {cap : I → Nat}

/-- At the field-free boundary the zero marks give the start. -/
theorem initial (T : Tests) (P : (Nat → Unit) → Marks H)
    (start : Agree (zeroMarks U n T) (P fun _ => ())) :
    Reach U n .start T (Prescribed (Gamma U) P) :=
  Pass62.initial U T _ start

end EH26.Frame.Boundary63

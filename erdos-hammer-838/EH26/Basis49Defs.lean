module

public import EH26.FrameBasis
public import EH26.FrameFiber

/-! The two lists count occurrences
in the negative and positive parts of an integer row. This permits use
of Cells.Forces.basis directly, with positive denominator k+1. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Natural
variable {F : Type} [Field F]

inductive Poly (A : F → Prop) (Y : List F) : F → Prop
  | const {x} : A x → Poly A Y x
  | var {x} : x ∈ Y → Poly A Y x
  | add {x y} : Poly A Y x → Poly A Y y → Poly A Y (x+y)
  | mul {x y} : Poly A Y x → Poly A Y y → Poly A Y (x*y)

def idFn (i : F) (_ : List F) := i

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

def Span (A : F → Prop) (γ : List F) (x : F) :=
  ∃ (k : Nat) (a c : List F) (b : F), a ⊆ γ ∧ c ⊆ γ ∧ A b ∧ b ≠ 0 ∧
    weights idFn [] a + (k+1) • val x = weights idFn [] c + val b

def Indep (A : F → Prop) : List F → Prop
  | [] => True
  | x::xs => ¬Span A xs x ∧ Indep A xs

structure Basis (A : F → Prop) (Y γ : List F) : Prop where
  good : ∀ g ∈ γ, Poly A Y g ∧ g ≠ 0
  indep : Indep A γ
  span : ∀ x, Poly A Y x → x ≠ 0 → Span A γ x

end EH26.Frame.Basis49

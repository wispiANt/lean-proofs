module

public import EH26.ValuedRename

/-! Uniform notation for the two scalar sorts. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory

inductive Kind where
  | field | group

abbrev State (F G : Type) := Env F × (Nat → G)

def LineType (F G : Type) : Kind → Type
  | .field => F
  | .group => G

instance [LE A] [LE B] (k : Kind) : LE (LineType A B k) := by cases k <;> simp [LineType] <;> infer_instance
instance [LT A] [LT B] (k : Kind) : LT (LineType A B k) := by cases k <;> simp [LineType] <;> infer_instance

instance (k : Kind) : LawfulOrderLT (LineType F G k) := by
  cases k
  · exact (inferInstance : LawfulOrderLT F)
  · exact (inferInstance : LawfulOrderLT G)

instance (k : Kind) : IsLinearOrder (LineType F G k) := by
  cases k
  · exact (inferInstance : IsLinearOrder F)
  · exact (inferInstance : IsLinearOrder G)

noncomputable def pushVar (a : State F G) : (k : Kind) → LineType F G k → State F G
  | .field, x => (adj a.1 x,a.2)
  | .group, x => (a.1,cons x a.2)

def eval (v : Valuation F G) (a : State F G) (p : Formula) := p.holds v a.1 a.2

def onLine (v : Valuation F G) (a : State F G) (k : Kind) (p : Formula) (x : LineType F G k) :=
  eval v (pushVar a k x) p

def bind : Kind → Formula → Formula
  | .field => .exF
  | .group => .exG

def le01 : Kind → Formula
  | .field => .pure (.neg (.less (.var 1 0 0) (.var 0 0 0)))
  | .group => .neg (.cmp (.var 1) (.var 0))

def use (k : Kind) (i n : Nat) (p : Formula) :=
  let f : Ren := fun j => match j with
    | 0 => i
    | m+1 => m+n
  match k with
  | .field => rename f id p
  | .group => rename id f p

def changes (p q : Formula) :=
  Formula.both (.neg (.both p q)) (.neg (.both (.neg p) (.neg q)))

def segment (k : Kind) (p : Formula) : Nat → Formula
  | 0 => .pure (.truth true)
  | n+1 => bind k (.both (le01 k) (bind k (.both (le01 k)
      (.both (changes (use k 0 3 p) (use k 1 3 p)) (use k 0 3 (segment k p n))))))

def near (k : Kind) (s p : Formula) :=
  bind k (.both s (.neg (bind k (.both (le01 k) (.both (use k 0 2 s) (.neg (use k 0 2 p)))))))

def count (k : Kind) (p : Formula) :=
  match k with
  | .field => Variation.fieldBound p.reduce
  | .group => Variation.groupBound p.reduce

variable (v : Valuation F G) (a : State F G) (k : Kind)
theorem count_ok (h : Laws v) (p : Formula) :
    Variation.Limited (count k p) (onLine v a k p) := by
  cases k
  · exact Variation.field h _ _ _
  · exact Variation.group h _ _ _

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem bind_iff (p : Formula) :
    eval v a (bind k p) ↔ ∃ x, eval v (pushVar a k x) p := by cases k <;> rfl

omit [OrderedRing F] [OrderedAdd G] in
theorem le01_iff (x y : LineType F G k) :
    eval v (pushVar (pushVar a k y) k x) (le01 k) ↔ x ≤ y := by
  cases k
  · change ¬ (y:F) < (x:F) ↔ _
    exact Std.not_lt
  · exact Std.not_lt

theorem use2 (x y : LineType F G k) (p : Formula) :
    eval v (pushVar (pushVar a k y) k x) (use k 0 2 p) ↔ eval v (pushVar a k x) p := by
  cases k
  · apply rename_iff v _ (Reads.id _)
    intro i; cases i <;> rfl
  · apply rename_iff v (Reads.id _)
    intro i; cases i <;> rfl

theorem use3 (x y z : LineType F G k) (p : Formula) :
    let b := pushVar (pushVar (pushVar a k z) k y) k x
    (eval v b (use k 0 3 p) ↔ eval v (pushVar a k x) p) ∧
    (eval v b (use k 1 3 p) ↔ eval v (pushVar a k y) p) := by
  cases k
  · constructor <;> apply rename_iff v _ (Reads.id _) <;> intro i <;> cases i <;> rfl
  · constructor <;> apply rename_iff v (Reads.id _) <;> intro i <;> cases i <;> rfl

end EH26.Valued

module

public import EH26.ValuedEdge

/-! Capture-free renaming of free blocks in both scalar sorts. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory
abbrev Ren := Nat → Nat

def bump (f : Ren) : Ren
  | 0 => 0
  | i+1 => f i + 1

def lift : Nat → Ren → Ren
  | 0, f => f
  | n+1, f => bump (lift n f)

def renameT (f : Ren) : Term → Term
  | .int i => .int i
  | .var i j k => .var (f i) j k
  | .add a b => .add (renameT f a) (renameT f b)
  | .mul a b => .mul (renameT f a) (renameT f b)

def renameS (f : Ren) : Sentence → Sentence
  | .truth b => .truth b
  | .equal a b => .equal (renameT f a) (renameT f b)
  | .less a b => .less (renameT f a) (renameT f b)
  | .neg p => .neg (renameS f p)
  | .both p q => .both (renameS f p) (renameS f q)
  | .ex i j p => .ex i j (renameS (bump f) p)

def renameL (f g : Ren) : Lin → Lin
  | .zero => .zero
  | .var i => .var (g i)
  | .val t => .val (renameT f t)
  | .plus a b => .plus (renameL f g a) (renameL f g b)
  | .scale n a => .scale n (renameL f g a)

def rename (f g : Ren) : Formula → Formula
  | .pure p => .pure (renameS f p)
  | .cmp a b => .cmp (renameL f g a) (renameL f g b)
  | .neg p => .neg (rename f g p)
  | .both p q => .both (rename f g p) (rename f g q)
  | .exF p => .exF (rename (bump f) g p)
  | .exG p => .exG (rename f (bump g) p)

def Reads {A : Type} (f : Ren) (x y : Nat → A) := ∀ i, x (f i) = y i

variable {f g : Ren} {e e' : Env F} {u u' : Nat → G}

theorem Reads.id {A : Type} (x : Nat → A) : Reads _root_.id x x := fun _ => rfl

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Reads.matrix (h : Reads f e e') {k d} (z : Matrix F k d) :
    Reads (bump f) (extend (ops F) z e) (extend (ops F) z e') := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Reads.cons (h : Reads g u u') (x : G) :
    Reads (bump g) (cons x u) (cons x u') := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem renameT_eq (a : Reads f e e') (t : Term) :
    (renameT f t).eval (ops F) e = t.eval (ops F) e' := by
  induction t <;> simp_all only [renameT,Term.eval,Reads]

theorem renameS_iff (a : Reads f e e') (p : Sentence) :
    (renameS f p).holds (ops F) e ↔ p.holds (ops F) e' := by
  induction p generalizing f e e' with
  | truth => rfl
  | equal | less => simp only [renameS,Sentence.holds,renameT_eq a]
  | neg _ ih => exact not_congr (ih a)
  | both _ _ ih jh => exact and_congr (ih a) (jh a)
  | ex _ _ _ ih => exact exists_congr fun M => ih (a.matrix M)

omit [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem renameL_eq (v : Valuation F G) (a : Reads f e e') (b : Reads g u u') (l : Lin) :
    (renameL f g l).eval v e u = l.eval v e' u' := by
  induction l <;> simp_all only [renameL,Lin.eval,renameT_eq a,Reads]

theorem rename_iff (v : Valuation F G) (a : Reads f e e') (b : Reads g u u') (p : Formula) :
    (rename f g p).holds v e u ↔ p.holds v e' u' := by
  induction p generalizing f g e e' u u' with
  | pure p => exact renameS_iff a p
  | cmp l r => simp only [rename,Formula.holds,renameL_eq v a b]
  | neg _ ih => exact not_congr (ih a b)
  | both _ _ ih jh => exact and_congr (ih a b) (jh a b)
  | exF _ ih => exact exists_congr fun x => ih (a.matrix (k:=1) (d:=1) (fun _ _ => x)) b
  | exG _ ih => exact exists_congr fun x => ih a (b.cons x)

end EH26.Valued

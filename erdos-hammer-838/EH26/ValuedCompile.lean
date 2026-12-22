module

public import EH26.ValuedElim
public import EH26.ValuedMenu

/-! Complete scalar elimination over words. Local tests of the
result are finite programs on polynomial signs and integer rows. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Indexed
variable {A B I : Type}

/-- Base lookups take ordered lists of indices. Free scalar parameters
can be included in each lookup. Quantified scalars are prepended to
every environment of their sort. -/
inductive Source (A B : Type) where
  | literal (b : Bool)
  | guard (b : B) (args : List Nat)
  | atom (a : A) (args : List Nat) (p : Formula)
  | neg (p : Source A B)
  | both (p q : Source A B)
  | block (n : Nat) (p : Source A B)
  | scalar (k : Kind) (p : Source A B)

def Source.holds (v : Valuation F G) (w : World A I F G) (g : B → List I → Prop)
    (ρ : Nat → I) : Source A B → Prop
  | .literal b => b = true
  | .guard b is => g b (is.map ρ)
  | .atom a is p => eval v (w (.base a) (is.map ρ)) p
  | .neg p => ¬ p.holds v w g ρ
  | .both p q => p.holds v w g ρ ∧ q.holds v w g ρ
  | .block n p => ∃ x, p.holds v w g (stack n x ρ)
  | .scalar k p => ∃ x, p.holds v (pushWorld w k x) g ρ

def Source.eliminate (seed : A) (d : Depth) : Source A B → Body A B
  | .literal b => .literal b
  | .guard b is => .guard b is
  | .atom a is p => .atom (.base a) is p
  | .neg p => .neg (p.eliminate seed d)
  | .both p q => .both (p.eliminate seed d) (q.eliminate seed d)
  | .block n p => .block n (p.eliminate seed d)
  | .scalar k p => project seed d k (p.eliminate seed (d.more k))

variable (v : Valuation F G) (h : Laws v) (w : World A I F G) (g : B → List I → Prop)
    (ρ : Nat → I) (alphabet : List I) (all : ∀ i, i ∈ alphabet) (seed : A)

include h all in
theorem Source.eliminate_iff (d : Depth) (good : Good d w) (p : Source A B) :
    (p.eliminate seed d).holds g (reader v w) ρ ↔ p.holds v w g ρ := by
  induction p generalizing d w ρ with
  | literal | guard | atom => rfl
  | neg _ ih => exact not_congr (ih _ _ _ good)
  | both _ _ ih jh => exact and_congr (ih _ _ _ good) (jh _ _ _ good)
  | block _ _ ih => exact exists_congr fun _ => ih _ _ _ good
  | scalar k _ ih =>
    rw [eliminate,project_iff v w g k ρ h good alphabet all]
    exact exists_congr fun x => ih _ _ _ (good.push k x)

structure Code where
  observations : List Term
  menu : Menu Bool

def code (p : Formula) : Code := ⟨p.observations,p.menu⟩

def encode : Body A B → Index A B Code
  | .literal b => .literal b
  | .guard b is => .guard b is
  | .atom a is p => .atom a is (code p)
  | .neg p => .neg (encode p)
  | .both p q => .both (encode p) (encode q)
  | .block n p => .block n (encode p)

def Source.compile (seed : A) (p : Source A B) := encode (p.eliminate seed ⟨0,0⟩)

structure Table where
  signs : Term → Sign
  answers : Row → Bool

def Table.check (t : Table) (c : Code) := Menu.run t.signs t.answers c.menu

def Accurate (v : Valuation F G) (a : State F G) (c : Code) (t : Table) :=
  (∀ p ∈ c.observations, Menu.signs a.1 p = t.signs p) ∧
  (∀ r ∈ c.menu.rows, dot r (obs v a.1 c.observations ++
    targets a.2 0 r.length) < 0 ↔ t.answers r = true)

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem dot_append {u : Nat → G} (p : Row) (xs : List G) (n i : Nat) (hn : p.length ≤ n) :
    dot p (xs ++ targets u i n) =
    dot p (xs ++ targets u i p.length) := by
  induction p generalizing xs n i with
  | nil => rfl
  | cons j p ih =>
    cases xs with
    | nil =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.nil_append,targets,List.length_cons,dot]
        exact congrArg (_ + ·) (ih [] n (i+1) (by simpa using hn))
    | cons x xs =>
      simp only [List.cons_append,dot]
      rw [ih xs n i (by simp at hn;omega),ih xs (j::p).length i (by simp)]

end Indexed
end EH26.Valued

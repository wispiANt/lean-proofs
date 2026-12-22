module

public import EH26.Round62

/-! Finite input for the pass compiler. Tables have a closed-world convention:
absent patterns return no observations. Each nonzero leading row contributes
the same integer vector to the recipe and the dominance comparison. -/

@[expose] public section
namespace EH26.Frame.Cert64
open Trajectory Cert50 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt

abbrev Table (α : Type) := List (List Nat × α)

def readAt {α : Type} (table : Table α) (k : List Nat) (fallback : α) :=
  ((table.find? (fun p => p.1 == k)).map Prod.snd).getD fallback

structure Winner where
  sign : Field.Sign
  top : Row
  others : List Row

/-- Dimensions are stored minus one. The inverse and forward matrices are
row-major arrays of scalar addresses. -/
structure Color where
  extra : Nat := 0
  inverse : List Nat := []
  forward : List Nat := []
  sharedRef : List Nat := []
  localRef : List Nat := []

abbrev Addr := Nat × Nat × Nat

structure Polynomial where
  vars : Table Addr
  term : Term
  sign : Field.Sign

structure Answer where
  column : Term
  more : List Term := []
  scalar : Sentence
  matrix : List Sentence := []
  colors : List Color
  basis : List Sentence := []
  region : Sentence
  first : Sentence
  dimension : Nat := 0
  width : Nat := 0
  terms : List Term := []
  polys : List Polynomial := []
  winners : Table (List Winner) := []
  incoming : Table (List Field.Sign) := []
  /-- Signs in generated polynomial order. -/
  coefficientSigns : List Field.Sign := []
  /-- Ordinal among live keys, in the order of the tests at this arity. -/
  proposals : Table (List Nat) := []

structure Fixed where
  shared : Nat
  common : Valued.Formula
  sites : List Valued.Formula
  rows : Table (List Lead52.RowTest)

/-- All lookup keys use ordinal positions in the round's finite alphabet. -/
structure Step where
  alphabet : Nat
  oldCommon : Nat
  oldLocal : Nat
  arities : List Nat
  body : Answer ⊕ Fixed

/-- A finite lookup in the word language. Each leaf names its own
truth-table column, so there is no equality test on functions or menus. -/
inductive Query where
  | literal (b : Bool)
  | lookup (column : Nat) (args : List Nat)
  | neg (p : Query)
  | both (p q : Query)
  | block (n : Nat) (p : Query)

def Query.program : Query → Search57.Program Nat
  | .literal b => .literal b
  | .lookup i xs => .guard i xs
  | .neg p => .neg p.program
  | .both p q => .both p.program q.program
  | .block n p => .block n p.program

def key {n : Nat} (i : Nat) (p : Valued.Indexed.Flat.Pattern (Fin n)) :=
  i :: p.r :: (p.colors.map Fin.val ++ p.order.map Fin.val)

/-- The original PivotTask has an unbounded list predicate and Nat-indexed
entries. Store their finite graphs, with false and zero away from support. -/
structure Pivot where
  arity : List Nat
  labels : Nat
  bound : Nat
  allowed : List (Nat × Nat × Nat × List (Nat × Ordering))
  anchor : Table Rat
  entry : Table Rat
  order : List (Bool × Nat × Nat × Ordering)

def Pivot.task (p : Pivot) (a k : Nat) : Sweep.PivotTask a k where
  dataCount := p.arity.length
  labelCount := p.labels
  arityBound := p.bound
  table := {
    arity := p.arity.get
    allowed := fun d x y ps =>
      (d.val,x.val,y.val,ps.map fun q => (q.1.val,q.2)) ∈ p.allowed
    anchor := fun d b l i => readAt p.anchor [d.val,b.toNat,l.val,i.val] 0
    entry := fun d b l j i => readAt p.entry [d.val,b.toNat,l.val,j,i.val] 0 }
  available := fun _ _ _ _ => inferInstanceAs (Decidable (_ ∈ p.allowed))
  order := fun b x y o => p.order.contains (b,x.val,y.val,o)

structure Base where
  rows : Nat
  cols : Nat
  alphabet : Nat
  scalar : Sentence
  lists : List (R.Enum.Block rows cols)
  words : List (Sweep.Formula (Fin alphabet))
  pivots : List (R.Enum.Block rows cols × Pivot)

def Base.pattern (b : Base) : R.Enum.Pattern :=
  ⟨b.rows,b.cols,b.alphabet,b.scalar,b.lists,b.words,
   b.pivots.map fun p => ⟨p.1,p.2.task b.alphabet p.1.length⟩⟩

structure Cert where
  /-- Terminal pass first. -/
  steps : List Step
  terminal : Tests
  base : Base
  queries : List Query
  truth : Table Sentence

def Cert.description (c : Cert) : Search57.Description Nat where
  base := c.base.pattern
  localTests := {
    guard := fun i p => readAt c.truth (key i p) (.truth false)
    atom := fun _ _ _ => .truth false }
  program := (c.queries.foldr Query.both (.literal true)).program

def unitStep : Step :=
  ⟨1,0,0,[1],.inl {
    column := .int 1, scalar := .truth true, region := .truth true, first := .truth true
    colors := [{ inverse := [0], forward := [0] }]
    winners := [([0],[⟨.pos,[1],[]⟩])] }⟩

end EH26.Frame.Cert64

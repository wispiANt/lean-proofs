module

public import ChanPak.Geometry
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.DeriveFintype
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

@[expose] public section


/-! A pair of bits distinguishes the head and tail of each incidence.
A vertex has only the first bit. A header precedes each vector.
The marked vertices share a label and one extra label is reserved. -/
open scoped Classical
open Set
namespace ChanPak.Wire

inductive Kind where
  | left | right | mark | extra | leP | leQ | fromP | fromQ
  deriving DecidableEq, Fintype
open Kind
structure Inc (ι : Type) where
  kind : Kind
  a : ι
  b : Option ι
  deriving Fintype

variable {P Q : Marked} {n : ℕ}

def facts (P Q : Marked) : Set (Inc (Idx P Q)) :=
  {r | (∃ i, r = ⟨left,u i,none⟩) ∨ (∃ j, r = ⟨right,v j,none⟩) ∨
    r = ⟨mark,w,none⟩ ∨ r = ⟨extra,z,none⟩ ∨
    (∃ i j : Rest P, i ≤ j ∧ r = ⟨leP,u i,some (u j)⟩) ∨
    (∃ i j : Rest Q, i ≤ j ∧ r = ⟨leQ,v i,some (v j)⟩) ∨
    (∃ i : Rest P, P.mark < i.val ∧ r = ⟨fromP,w,some (u i)⟩) ∨
    (∃ j : Rest Q, Q.mark < j.val ∧ r = ⟨fromQ,w,some (v j)⟩)}

structure Row (n : ℕ) where
  pos : Option (Fin n)
  neg : Option (Fin n)
  rhs : Fin 4

abbrev Bundle (α : Type) := Fin 3 → Bool → α
abbrev Out (n : ℕ) := List (Bundle (Row n))
abbrev Src := Kind ⊕ (Kind × Bool × Bool)
abbrev Dst := Bundle (Fin 4) ⊕ Bundle (Bool × Bool)

def bound (p q d t : Fin 4) (k : Kind) (lo : Bool) : Fin 4 :=
  match k with
  | left => if lo then 0 else p
  | right => if lo then 0 else q
  | mark => if lo then 0 else t
  | extra => if lo then 0 else d
  | fromQ => p
  | _ => 0

def rev (k : Kind) (lo : Bool) : Bool :=
  match k with
  | leP | fromP => true
  | leQ | fromQ => false
  | _ => lo

def rhs (k : Kind) : Bundle (Fin 4) :=
  ![bound 2 1 1 3 k, bound 1 2 1 3 k, bound 1 1 0 2 k]

def makeRow (e : Fin n ≃ Idx P Q) (r : Inc (Idx P Q)) (p q d t : Fin 4) (lo : Bool) : Row n :=
  let a := some (e.symm r.a)
  let b := r.b.map e.symm
  if rev r.kind lo then ⟨b,a,bound p q d t r.kind lo⟩ else ⟨a,b,bound p q d t r.kind lo⟩

def bundle (e : Fin n ≃ Idx P Q) (r : Inc (Idx P Q)) : Bundle (Row n) :=
  ![makeRow e r 2 1 1 3, makeRow e r 1 2 1 3, makeRow e r 1 1 0 2]

def bit (a : Option (Fin n)) (j : Fin n) : Bool := decide (a = some j)
def inputRow (e : Fin n ≃ Idx P Q) (r : Inc (Idx P Q)) : List Src :=
  .inl r.kind :: List.ofFn fun j : Fin n =>
    .inr (r.kind, bit (some (e.symm r.a)) j, bit (r.b.map e.symm) j)
def outputRow (r : Bundle (Row n)) : List Dst :=
  .inl (fun i l => (r i l).rhs) :: List.ofFn fun j : Fin n =>
    .inr (fun i l => (bit (r i l).pos j, bit (r i l).neg j))

def emit : Src → Dst
  | .inl k => .inl (rhs k)
  | .inr (k,a,b) => .inr (fun _ l => if rev k l then (b,a) else (a,b))

def encode (T : Out n) : List Dst := T.flatMap outputRow

theorem emit_row (e : Fin n ≃ Idx P Q) (r : Inc (Idx P Q)) :
    (inputRow e r).map emit = outputRow (bundle e r) := by
  simp only [inputRow, outputRow, List.map_cons, List.map_ofFn]
  congr 1
  · apply congrArg Sum.inl
    funext i l
    fin_cases i <;> simp [rhs, bundle, makeRow] <;> split <;> rfl
  · apply congrArg List.ofFn
    funext j
    apply congrArg Sum.inr
    funext i l
    fin_cases i <;> simp [bundle, makeRow] <;> split <;> rfl

theorem transduce (e : Fin n ≃ Idx P Q) (L : List (Inc (Idx P Q))) :
    (L.flatMap (inputRow e)).map emit = encode (L.map (bundle e)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [encode, List.flatMap_cons, List.map_append, List.map_cons,
      emit_row] at ih ⊢; rw [ih]
end ChanPak.Wire

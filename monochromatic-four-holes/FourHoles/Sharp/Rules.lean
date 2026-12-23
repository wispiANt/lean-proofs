module
public import FourHoles.Sharp.Drawing
import Mathlib.Tactic.Tauto
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical

inductive Mode | corner | first | same | different deriving DecidableEq
inductive Atom
  | t (a b c : Nat)
  | e (a b c : Nat)
  | r (a : Nat)
  | w (a b c x : Nat)
  | x (a b : Nat)
  | y (a b : Nat)
  | h (a b : Nat)
  | f (a b c : Nat)
  deriving DecidableEq
open Atom
abbrev Lit := Atom × Bool
abbrev Row := List Lit
def pos (u : Atom) : Lit := (u,true)
def neg (u : Atom) : Lit := (u,false)
def inv (u : Lit) : Lit := (u.1,!u.2)

variable {n a b c z : Nat} (d : Drawing n) (m : Mode)
def hidden (a b : Nat) := ∃ i, a < i ∧ i < b ∧ d.up a i b
def supports (a b i : Nat) :=
  match m with
  | .corner => d.below a i ∧ d.below i b ∧ ¬ d.up a b i
  | .first => d.below a i ∧ d.below i b ∧ d.up a b i
  | _ => a < i ∧ i < b ∧ ¬ d.up a i b
def covered (a b : Nat) := ∃ i < n, i ≠ a ∧ i ≠ b ∧ supports d m a b i

def interp : Atom → Prop
  | .t i j k => d.up i j k
  | .e i j k => d.marked i j k
  | .r i => d.red i
  | .w i j k l => d.block i j k l
  | .x i j => hidden d i j
  | .y i j => d.below i j
  | .h i j => covered d m i j
  | .f i j k => supports d m i j k

def TrueLit (u : Lit) := (interp d m u.1 ↔ u.2 = true)
def Valid (row : Row) := ∃ u ∈ row, TrueLit d m u
def AllValid (rows : List Row) := ∀ row ∈ rows, Valid d m row
@[simp] theorem validCons (u us) : Valid d m (u::us) ↔ TrueLit d m u ∨ Valid d m us := by
  simp [Valid]
@[simp] theorem validNil : ¬Valid d m [] := by simp [Valid]
@[simp] theorem positive (u) : TrueLit d m (pos u) ↔ interp d m u := by simp [TrueLit,pos]
@[simp] theorem negative (u) : TrueLit d m (neg u) ↔ ¬interp d m u := by simp [TrueLit,neg]
@[simp] theorem inverse (u) : TrueLit d m (inv u) ↔ ¬TrueLit d m u := by
  unfold TrueLit inv
  cases u.2 <;> simp
@[simp] theorem validAppend (us vs) : Valid d m (us ++ vs) ↔ Valid d m us ∨ Valid d m vs := by
  simp [Valid, or_and_right,exists_or]

def quartet (i j k l : Nat) : List Row :=
  let A := t i j k
  let B := t i j l
  let C := t i k l
  let D := t j k l
  let p := neg (e i j k)
  let q := neg (e i j l)
  let s := neg (e i k l)
  let u := neg (w i j l k)
  let v := neg (w i k l j)
  [[neg A,pos B,neg C],[pos A,neg B,pos C],[neg A,pos C,neg D],[pos A,neg C,pos D],
   [neg A,neg D,p,s],[pos A,pos D,p,s],[pos B,neg C,q,s],[neg B,pos C,q,s],
   [u,pos C,pos D],[u,neg C,neg D],[v,pos A,pos B],[v,neg A,neg B]]

theorem quartetSound (ab : a < b) (bc : b < c) (cz : c < z) (zn : z < n) :
    AllValid d m (quartet a b c z) := by
  have pk := packet _ _ _ _ (d.sorted ab (by omega)) (d.sorted bc (by omega)) (d.sorted cz zn)
  change BetweenSigns (d.up a b c) (d.up a b z) (d.up a c z) ∧
    BetweenSigns (d.up a b c) (d.up a c z) (d.up b c z) at pk
  unfold BetweenSigns at pk
  have dg := d.noDiagonal ab bc cz zn
  have ch := d.changes ab bc cz zn
  simp [AllValid,quartet,interp]
  exact ⟨pk.1.1,pk.1.2,pk.2.1,pk.2.2,by grind only,by grind only,by grind only,by grind only,
    by grind only,by grind only,by grind only,by grind only⟩

def between (i j : Nat) := (List.range j).filter fun k => decide (i < k)
def blockers (i j k : Nat) : Row :=
  ((between i k).filter fun l => l != j).map fun l => pos (w i j k l)
def triangles (i j k : Nat) : List Row :=
  let base := pos (e i j k) :: blockers i j k
  [base ++ [pos (r i),pos (r j),pos (r k)],base ++ [neg (r i),neg (r j),neg (r k)]]

theorem triangleSound (ab : a < b) (bc : b < c) (cn : c < n) :
    AllValid d m (triangles a b c) := by
  have claim : (d.red a ↔ d.red b) → (d.red b ↔ d.red c) →
      d.marked a b c ∨ Valid d m (blockers a b c) := by
    intro s u
    rcases d.markOrBlock ab bc cn s u with ok|⟨l,al,lc,ne,bl⟩
    · exact .inl ok
    right
    refine ⟨pos (w a b c l),List.mem_map.mpr ⟨l,?_,rfl⟩,(positive _ _ _).mpr bl⟩
    simp [between,al,lc,ne]
  simp [triangles,AllValid,interp]
  grind only
end FourHoles.CornerGeometry

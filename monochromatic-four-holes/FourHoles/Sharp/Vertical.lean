module
public import FourHoles.Sharp.Fidelity
import Mathlib.Tactic.Linarith
@[expose] public section
namespace FourHoles.CornerGeometry
open Atom
variable {n i j k : Nat} (d : Drawing n) (m : Mode)

def distinctY := ∀ a b, a < n → b < n → a ≠ b → d.p a 1 ≠ d.p b 1
def lessY (a b : Nat) := if a < b then pos (y a b) else neg (y b a)
def orient (a b c : Nat) : Lit :=
  if a < b then
    if b < c then pos (t a b c) else if a < c then neg (t a c b) else pos (t c a b)
  else
    if a < c then neg (t b a c) else if b < c then pos (t b c a) else neg (t c b a)

theorem lessSound (hy : distinctY d) (a : i < n) (b : j < n) (ab : i ≠ j) :
    TrueLit d m (lessY i j) ↔ d.below i j := by
  unfold lessY
  split
  · simp [interp]
  · simp [interp,Drawing.below,le_iff_lt_or_eq,hy i j a b ab]

theorem orientSound (a : i < n) (b : j < n) (c : k < n) (ab : i ≠ j) (ac : i ≠ k)
    (bc : j ≠ k) : TrueLit d m (orient i j k) ↔ d.up i j k := by
  unfold orient
  split
  · split
    · simp [interp]
    split
    · have nz := d.nz (i := i) (j := k) (by omega) (by omega) b
      simp only [negative,interp,Drawing.up,Turn,swapLast (d.p i) (d.p k) (d.p j)]
      rcases lt_or_gt_of_ne nz with hn|hn <;> constructor <;> intro h <;> linarith
    · simp only [positive,interp,Drawing.up,Turn,rotate (d.p k) (d.p i) (d.p j)]
  · split
    · have nz := d.nz (i := j) (j := i) (by omega) (by omega) c
      simp only [negative,interp,Drawing.up,Turn,reverseArea (d.p j) (d.p i) (d.p k)]
      rcases lt_or_gt_of_ne nz with hn|hn <;> constructor <;> intro h <;> linarith
    split
    · simp only [positive,interp,Drawing.up,Turn,rotate (d.p i) (d.p j) (d.p k)]
    · have nz := d.nz (i := k) (j := j) (by omega) (by omega) a
      simp only [negative,interp,Drawing.up,Turn,rotate (d.p k) (d.p i) (d.p j),
        swapLast (d.p k) (d.p j) (d.p i)]
      rcases lt_or_gt_of_ne nz with hn|hn <;> constructor <;> intro h <;> linarith

def yTriple (a b c : Nat) : List Row :=
  let A := y a b
  let B := y a c
  let C := y b c
  let D := t a b c
  [[neg A,pos B,neg C],[pos A,neg B,pos C],[neg A,pos C,neg D],[pos A,neg C,pos D]]

theorem ySound (ab : i < j) (bc : j < k) (cn : k < n) : AllValid d m (yTriple i j k) := by
  have s := heights _ _ _ (d.sorted ab (bc.trans cn)) (d.sorted bc cn)
  simp [AllValid,yTriple,interp]
  exact ⟨s.1.1,s.1.2,s.2.1,s.2.2⟩

def direction (a b c : Nat) := if m = .corner then orient a b c else inv (orient a b c)
def facing (a b c : Nat) := if m = .corner then d.up a b c else ¬d.up a b c

theorem directionSound (a : i < n) (b : j < n) (c : k < n) (ab : i ≠ j) (ac : i ≠ k)
    (bc : j ≠ k) : TrueLit d m (direction m i j k) ↔ facing d m i j k := by
  unfold direction facing
  split <;> simp [orientSound d m a b c ab ac bc]

def yWitness (a b c : Nat) : List Row :=
  let u := neg (f a b c)
  [[u,lessY a c],[u,lessY c b],[u,inv (direction m a b c)]]

theorem witnessSound (hy : distinctY d) (mode : m = .corner ∨ m = .first)
    (a : i < n) (b : j < n) (c : k < n) (ab : i ≠ j) (ac : i ≠ k) (bc : j ≠ k) :
    AllValid d m (yWitness m i j k) := by
  have u : supports d m i j k → d.below i k ∧ d.below k j ∧ ¬facing d m i j k := by
    rcases mode with rfl|rfl <;> simp [facing,supports]
  simp [AllValid,yWitness,interp,lessSound d m hy a c ac,lessSound d m hy c b bc.symm,
    directionSound d m a b c ab ac bc]
  grind only
end FourHoles.CornerGeometry

module
public import FourHoles.Sharp.Rules
@[expose] public section
namespace FourHoles.CornerGeometry
open Atom
variable {n a b c : Nat} (d : Drawing n) (m : Mode)

/-- On the bottom face no clear red pair and no clear blue cap. -/
structure Bottom : Prop where
  pair : ∀ i j, i < j → j < n → d.red i → d.red j → hidden d i j
  cap : ∀ i j k, i < j → j < k → k < n → ¬ d.red i → ¬ d.red j → ¬ d.red k →
    ¬ d.up i j k → hidden d i j ∨ hidden d j k

def lowerPair (i j : Nat) : List Row :=
  [neg (x i j) :: (between i j).map (fun k => pos (t i k j)),
   [neg (r i),neg (r j),pos (x i j)]]
def lowerTriple (i j k : Nat) : Row :=
  [pos (r i),pos (r j),pos (r k),pos (t i j k),pos (x i j),pos (x j k)]

theorem lowerSound (lo : Bottom d) (ab : a < b) (bn : b < n) :
    AllValid d m (lowerPair a b) := by
  have p := lo.pair a b ab bn
  simp [lowerPair,AllValid,interp]
  constructor
  · apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨i,ai,ib,u⟩ := not_not.mp h
    refine ⟨pos (t a i b),List.mem_map.mpr ⟨i,?_,rfl⟩,(positive _ _ _).mpr u⟩
    simp [between,ai,ib]
  · grind only

theorem lowerCap (lo : Bottom d) (ab : a < b) (bc : b < c) (cn : c < n) :
    Valid d m (lowerTriple a b c) := by
  have h := lo.cap a b c ab bc cn
  simp [lowerTriple,interp]
  grind only

def color (i : Nat) := if m = .different ∨ m = .first then neg (r i) else pos (r i)
def forbiddenColor (i : Nat) := if m = .different ∨ m = .first then ¬d.red i else d.red i
@[simp] theorem colorSound (i) : TrueLit d m (color m i) ↔ forbiddenColor d m i := by
  unfold color forbiddenColor
  split <;> simp [interp]

structure Top : Prop where
  pair : ∀ i j, i < j → j < n → forbiddenColor d m i → forbiddenColor d m j → covered d m i j
  cup : ∀ i j k, i < j → j < k → k < n → ¬ forbiddenColor d m i → ¬ forbiddenColor d m j →
    ¬ forbiddenColor d m k → d.up i j k → covered d m i j ∨ covered d m j k

def upperPair (i j : Nat) : List Row :=
  [neg (h i j) :: (between i j).map (fun k => neg (t i k j)),
   [inv (color m i),inv (color m j),pos (h i j)]]
def upperTriple (i j k : Nat) : Row :=
  [color m i,color m j,color m k,neg (t i j k),pos (h i j),pos (h j k)]

theorem upperSound (hi : Top d m) (mode : m = .same ∨ m = .different)
    (ab : a < b) (bn : b < n) : AllValid d m (upperPair m a b) := by
  have p := hi.pair a b ab bn
  simp [upperPair,AllValid,interp]
  constructor
  · apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨i,_,_,_,u⟩ := not_not.mp h
    have s : a < i ∧ i < b ∧ ¬d.up a i b := by rcases mode with rfl|rfl <;> exact u
    refine ⟨neg (t a i b),List.mem_map.mpr ⟨i,?_,rfl⟩,(negative _ _ _).mpr s.2.2⟩
    simp [between,s.1,s.2.1]
  · grind only

theorem upperCup (hi : Top d m) (ab : a < b) (bc : b < c) (cn : c < n) :
    Valid d m (upperTriple m a b c) := by
  have h := hi.cup a b c ab bc cn
  simp [upperTriple,interp]
  grind only
end FourHoles.CornerGeometry

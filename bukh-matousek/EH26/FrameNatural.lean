module

public import EH26.FrameQuotient
public import EH26.FrameValue

@[expose] public section

/-! Instantiation of Frame.Valuation with the natural valuation.
The quotient detects comparisons by all integer factors exactly. -/
noncomputable section
namespace EH26.Frame.Natural
open Lean.Grind Std
open scoped Classical
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

instance : LE (Group F) where
  le := Quotient.lift₂ (s₁:=eqv F) (s₂:=eqv F) (fun a b => Bounded a.val b.val) (by
    intro x y x' y' hx hy
    exact propext ⟨fun h => hx.2.trans (h.trans hy.1),fun h => hx.1.trans (h.trans hy.2)⟩)

theorem of_le (a b : Pos F) : ofPos a ≤ ofPos b ↔ Bounded a.val b.val := Iff.rfl

instance : LT (Group F) := ⟨fun x y => ¬y ≤ x⟩

instance : IsLinearOrder (Group F) where
  le_refl x := by
    obtain ⟨a,rfl⟩ := rep x
    exact (of_le _ _).mpr (bounded_of_le (le_refl _))
  le_trans x y z := by
    obtain ⟨a,rfl⟩ := rep x
    obtain ⟨b,rfl⟩ := rep y
    obtain ⟨c,rfl⟩ := rep z
    simp only [of_le]
    exact Bounded.trans
  le_antisymm x y := by
    obtain ⟨a,rfl⟩ := rep x
    obtain ⟨b,rfl⟩ := rep y
    exact fun h k => of_eq.mpr ⟨h,k⟩
  le_total x y := by
    obtain ⟨a,rfl⟩ := rep x
    obtain ⟨b,rfl⟩ := rep y
    simp only [of_le]
    rcases LinearOrder.trichotomy a.val b.val with lt | eq | gt
    · exact .inl (bounded_of_le (Preorder.le_of_lt lt))
    · exact .inl (bounded_of_le (by rw [eq]; exact le_refl _))
    · exact .inr (bounded_of_le (Preorder.le_of_lt gt))

instance : LawfulOrderLT (Group F) where
  lt_iff x y := by
    change ¬y ≤ x ↔ x ≤ y ∧ ¬y ≤ x
    exact ⟨fun h => ⟨(show x ≤ y ∨ y ≤ x from le_total).resolve_right h,h⟩,And.right⟩

instance : OrderedAdd (Group F) where
  add_le_left_iff {x y} z := by
    obtain ⟨a,rfl⟩ := rep x
    obtain ⟨b,rfl⟩ := rep y
    obtain ⟨c,rfl⟩ := rep z
    exact scale a.val b.val c.2

def val (x : F) : Group F :=
  if h : 0 < x then ofPos ⟨x,h⟩ else if k : 0 < -x then ofPos ⟨-x,k⟩ else 0

theorem pos {x : F} (h : 0 < x) : val x = ofPos ⟨x,h⟩ := dite_eq_left h

theorem neg (x : F) : val (-x) = val x := by
  by_cases h : 0 < x
  · rw [pos h,val,dite_eq_right (show ¬0 < -x by grind),dite_eq_left (show 0 < - -x by grind)]
    exact congrArg ofPos (Subtype.ext (AddCommGroup.neg_neg _))
  by_cases k : 0 < -x
  · rw [pos k,val,dite_eq_right h,dite_eq_left k]
  rw [show x = 0 by grind,AddCommGroup.neg_zero]

theorem pos_mul {x y : F} (h : 0 < x) (k : 0 < y) : val (x*y) = val x + val y := by
  rw [pos (OrderedRing.mul_pos h k),pos h,pos k]
  rfl

theorem mul {x y : F} (h : x ≠ 0) (k : y ≠ 0) : val (x*y) = val x + val y := by
  by_cases a : 0 < x
  · by_cases b : 0 < y
    · exact pos_mul a b
    have e := pos_mul a (show 0 < -y by grind)
    rwa [show x * -y = -(x*y) by grind,neg,neg] at e
  by_cases b : 0 < y
  · have e := pos_mul (show 0 < -x by grind) b
    rwa [show -x * y = -(x*y) by grind,neg,neg] at e
  have e := pos_mul (show 0 < -x by grind) (show 0 < -y by grind)
  rwa [show -x * -y = x*y by grind,neg,neg] at e

theorem twice_pos {x : F} (p : 0 < x) : val (x+x) = val x := by
  rw [pos (show 0 < x+x by grind),pos p,of_eq]
  refine ⟨⟨2,?_⟩,bounded_of_le (show x ≤ x+x by grind)⟩
  change x+x ≤ (1+1 : Nat) • x
  rw [NatModule.add_nsmul,NatModule.one_nsmul]
  exact le_refl _

def value (F : Type) [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] : Valuation F (Group F) where
  val := val
  mul := mul
  mono {x y} p le := by
    rw [pos p,pos (Preorder.lt_of_lt_of_le p le),of_le]
    exact bounded_of_le le
  twice x := by
    by_cases h : 0 < x
    · exact twice_pos h
    by_cases k : 0 < -x
    · have eq := twice_pos k
      rwa [show -x + -x = -(x+x) by grind,neg,neg] at eq
    rw [show x = 0 by grind,AddCommMonoid.add_zero]

theorem lt_iff {x y : F} (h : 0 < x) (k : 0 < y) : val x < val y ↔ Tiny x y := by
  rw [pos h,pos k,tiny_iff]
  rfl

theorem onto (g : Group F) : ∃ x, 0 < x ∧ val x = g := by
  obtain ⟨a,rfl⟩ := rep g
  exact ⟨a.val,a.2,pos a.2⟩

end EH26.Frame.Natural

module

public import EH26.FrameModule
public import EH26.FrameSizes

@[expose] public section

/-! The natural value group of any ordered field as a quotient by
two-sided comparability by integer factors. -/
namespace EH26.Frame.Natural
open Lean.Grind Std

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

abbrev Pos (F : Type) [Field F] [LT F] := {x : F // 0 < x}

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem mul_factor (a b : F) (n : Nat) : (n • a) * b = n • (a*b) := by
  induction n with
  | zero => simp [NatModule.zero_nsmul,Semiring.zero_mul]
  | succ n ih =>
    rw [NatModule.add_one_nsmul,NatModule.add_one_nsmul,Semiring.right_distrib,ih]

theorem scale (x y : F) {z : F} (hz : 0 < z) :
    Bounded x y ↔ Bounded (x*z) (y*z) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [← mul_factor]
    exact OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt hz)
  rintro ⟨n,h⟩
  rw [← mul_factor] at h
  have k := OrderedRing.mul_le_mul_of_nonneg_right h
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hz))
  rw [Semiring.mul_assoc,Semiring.mul_assoc,Field.mul_inv_cancel (Preorder.ne_of_gt hz),
    Semiring.mul_one,Semiring.mul_one] at k
  exact ⟨n,k⟩

def product (x y : Pos F) : Pos F := ⟨x.val*y.val,OrderedRing.mul_pos x.2 y.2⟩

def inverse (x : Pos F) : Pos F := ⟨x.val⁻¹,Field.IsOrdered.inv_pos_iff.mpr x.2⟩

def unit (F : Type) [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] : Pos F := ⟨1,OrderedRing.zero_lt_one⟩

theorem inv_le (x y : Pos F) (h : Bounded x.val y.val) :
    Bounded (inverse y).val (inverse x).val := by
  rw [scale _ _ x.2,scale _ _ y.2]
  change Bounded (y.val⁻¹*x.val*y.val) (x.val⁻¹*x.val*y.val)
  rw [CommSemiring.mul_comm (y.val⁻¹),Semiring.mul_assoc,
      Field.inv_mul_cancel (Preorder.ne_of_gt y.2),Field.inv_mul_cancel (Preorder.ne_of_gt x.2),
      Semiring.mul_one,Semiring.one_mul]
  exact h

theorem product_le (x x' y y' : Pos F) (hx : Bounded x.val x'.val) (hy : Bounded y.val y'.val) :
    Bounded (product x y).val (product x' y').val := by
  refine ((scale _ _ y.2).mp hx).trans ?_
  change Bounded (x'.val*y.val) (x'.val*y'.val)
  rw [CommSemiring.mul_comm,CommSemiring.mul_comm x'.val]
  exact (scale _ _ x'.2).mp hy

def eqv (F : Type) [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] : Setoid (Pos F) where
  r x y := Comparable x.val y.val
  iseqv :=
    ⟨fun _ => ⟨bounded_of_le (le_refl _),bounded_of_le (le_refl _)⟩,
      fun h => Comparable.symm h,fun h k => Comparable.trans h k⟩

def Group (F : Type) [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] := Quotient (eqv F)

def ofPos (x : Pos F) : Group F := Quotient.mk _ x

theorem rep (x : Group F) : ∃ y : Pos F, x = ofPos y := by
  exact Quotient.inductionOn (motive:=fun q => ∃ y : Pos F, q = ofPos y) x fun y => ⟨y,rfl⟩

instance : Zero (Group F) := ⟨ofPos (unit F)⟩
instance : Add (Group F) where
  add := Quotient.lift₂ (fun x y => ofPos (product x y)) (by
    intro x y x' y' hx hy
    exact Quotient.sound (s:=eqv F)
      ⟨product_le _ _ _ _ hx.1 hy.1,product_le _ _ _ _ hx.2 hy.2⟩)
instance : Neg (Group F) where
  neg := Quotient.lift (fun x => ofPos (inverse x)) (by
    intro x y h
    exact Quotient.sound (s:=eqv F) ⟨inv_le _ _ h.2,inv_le _ _ h.1⟩)
instance : Sub (Group F) := ⟨fun a b => a + -b⟩

theorem of_eq {x y : Pos F} : ofPos x = ofPos y ↔ Comparable x.val y.val :=
  ⟨Quotient.exact,Quotient.sound (s:=eqv F) (a:=x) (b:=y)⟩

theorem add (x y : Pos F) : ofPos x + ofPos y = ofPos (product x y) := rfl

instance group : AddCommGroup (Group F) where
  add_zero x := by
    obtain ⟨a,rfl⟩ := rep x
    change ofPos (product a (unit F)) = ofPos a
    exact congrArg ofPos (Subtype.ext (Semiring.mul_one _))
  add_comm x y := by
    obtain ⟨a,rfl⟩ := rep x
    obtain ⟨b,rfl⟩ := rep y
    exact congrArg ofPos (Subtype.ext (CommSemiring.mul_comm _ _))
  add_assoc x y z := by
    obtain ⟨a,rfl⟩ := rep x
    obtain ⟨b,rfl⟩ := rep y
    obtain ⟨c,rfl⟩ := rep z
    exact congrArg ofPos (Subtype.ext (Semiring.mul_assoc _ _ _))
  neg_add_cancel x := by
    obtain ⟨a,rfl⟩ := rep x
    exact congrArg ofPos (Subtype.ext (Field.inv_mul_cancel (Preorder.ne_of_gt a.2)))
  sub_eq_add_neg _ _ := rfl

instance : IntModule (Group F) := Repeat.asModule _

end EH26.Frame.Natural

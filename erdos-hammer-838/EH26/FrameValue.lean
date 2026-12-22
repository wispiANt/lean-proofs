module

public import Std

/-! Values increase with magnitude. The value of zero is never used.
The leading term law, including its sign, follows from monotonicity on
positive elements, invariance under doubling and multiplicativity. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std

structure Valuation (F G : Type) [Field F] [LE F] [LT F] [IntModule G] [LE G] where
  val : F → G
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y
  mono : ∀ {x y}, 0 < x → x ≤ y → val x ≤ val y
  twice : ∀ x, val (x+x) = val x

variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] {d : Nat}

namespace Valuation
variable (v : Valuation F G)

def Small (x : F) (a : G) : Prop := x = 0 ∨ v.val x < a

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem one : v.val 1 = 0 := by
  have h := v.mul Field.zero_ne_one.symm Field.zero_ne_one.symm
  rw [Semiring.one_mul] at h
  grind

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem neg (x : F) : v.val (-x) = v.val x := by
  by_cases z : x = 0
  · subst x
    rw [AddCommGroup.neg_zero]
  have nz : -x ≠ 0 := by grind
  have h := v.mul nz nz
  rw [show -x * -x = x*x by grind,v.mul z z] at h
  grind

theorem smaller {x y : F} (pos : 0 < x) (sm : v.Small y (v.val x)) :
    -x < y ∧ y < x := by
  rcases sm with e | sm
  · grind
  constructor
  · by_cases le : x ≤ -y
    · have h := v.mono pos le
      rw [v.neg] at h
      exact False.elim (Preorder.not_ge_of_lt sm h)
    grind
  · by_cases le : x ≤ y
    · exact False.elim (Preorder.not_ge_of_lt sm (v.mono pos le))
    grind

theorem perturb {x y : F} (pos : 0 < x) (sm : v.Small y (v.val x)) :
    0 < x+y ∧ v.val (x+y) = v.val x := by
  have b := v.smaller pos sm
  have p : 0 < x+y := by grind
  have sm2 : v.Small (y+y) (v.val x) := by
    rcases sm with z | lt
    · exact .inl (by grind)
    · exact .inr (by rwa [v.twice])
  have c := v.smaller pos sm2
  have e := v.mono p (show x+y ≤ x+x by grind)
  have f := v.mono pos (show x ≤ x+y+(x+y) by grind)
  rw [v.twice] at e f
  exact ⟨p,by grind⟩

theorem signed {x y : F} (nz : x ≠ 0) (sm : v.Small y (v.val x)) :
    x+y ≠ 0 ∧ (0 < x+y ↔ 0 < x) ∧ v.val (x+y) = v.val x := by
  by_cases p : 0 < x
  · have := v.perturb p sm
    grind
  have ns : v.Small (-y) (v.val (-x)) := by
    unfold Small
    rw [v.neg,v.neg]
    rcases sm with z | lt
    · exact .inl (by grind)
    · exact .inr lt
  obtain ⟨h,e⟩ := v.perturb (show 0 < -x by grind) ns
  rw [show -x + -y = -(x+y) by grind,v.neg,v.neg] at e
  grind

theorem small_add {x y : F} {a : G} (hx : v.Small x a) (hy : v.Small y a) :
    v.Small (x+y) a := by
  rcases hx with rfl | hx
  · rwa [AddCommMonoid.zero_add]
  rcases hy with rfl | hy
  · exact .inr (by rwa [AddCommMonoid.add_zero])
  by_cases h : x+y = 0
  · exact .inl h
  right
  by_cases e : v.val (x+y) < a
  · exact e
  have sm : v.Small (-x) (v.val (x+y)) := .inr (by rw [v.neg]; grind)
  have eq := (v.signed h sm).2.2
  rw [show x+y + -x = y by grind] at eq
  grind

end Valuation
end EH26.Frame

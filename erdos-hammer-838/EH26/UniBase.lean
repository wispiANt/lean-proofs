module

public import EH26.FieldAdapter

/-! Ordered fields and signs for the scalar solver. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

@[implicit_reducible] def ops (F : Type) [Lean.Grind.Field F] [LT F] : Ops F :=
  ⟨Int.cast, (· + ·), (· * ·), (· < ·)⟩

def sign (a : F) : Sign := if a < 0 then .neg else if a = 0 then .zero else .pos

def sg (a : F) : Int := (sign a).val

theorem sg_eq (a : F) : sg a = 0 ↔ a = 0 := by unfold sg sign; split <;> grind [Sign.val]
theorem sg_pos {a : F} (h : 0 < a) : sg a = 1 := by unfold sg sign; split <;> grind [Sign.val]
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem sg_neg {a : F} (h : a < 0) : sg a = -1 := by simp [sg,sign,h,Sign.val]
theorem sg_sq {a : F} (h : a ≠ 0) : sg a * sg a = 1 := by
  by_cases t : a < 0
  · rw [sg_neg t]; decide
  · rw [sg_pos (a:=a) (by grind)]; decide

theorem sg_mul (a b : F) : sg (a*b) = sg a * sg b := by
  have A : a < 0 ∨ a = 0 ∨ 0 < a := by grind
  have B : b < 0 ∨ b = 0 ∨ 0 < b := by grind
  rcases A with l|rfl|r <;> rcases B with u|rfl|v
  · rw [sg_neg l,sg_neg u,sg_pos (OrderedRing.mul_pos_of_neg_of_neg l u)]; decide
  · simp [Semiring.mul_zero,(sg_eq (0:F)).mpr rfl]
  · rw [sg_neg l,sg_pos v,sg_neg (OrderedRing.mul_neg_of_neg_of_pos l v)]; decide
  · simp [Semiring.zero_mul,(sg_eq (0:F)).mpr rfl]
  · simp [Semiring.zero_mul,(sg_eq (0:F)).mpr rfl]
  · simp [Semiring.zero_mul,(sg_eq (0:F)).mpr rfl]
  · rw [sg_pos r,sg_neg u,sg_neg (OrderedRing.mul_neg_of_pos_of_neg r u)]; decide
  · simp [Semiring.mul_zero,(sg_eq (0:F)).mpr rfl]
  · rw [sg_pos r,sg_pos v,sg_pos (OrderedRing.mul_pos r v)]; decide

theorem sg_cast (a : Int) : sign (a:F) = Sign.ofInt a := by
  have pos : ∀ n : Nat, 0 < ((↑n + 1 : Int) : F) := by
    intro n
    rw [Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_natCast,Lean.Grind.Ring.intCast_one]
    have := OrderedRing.ofNat_nonneg (R := F) n
    rw [Semiring.ofNat_eq_natCast] at this
    have := OrderedRing.zero_lt_one (R := F)
    grind
  have eq : (a:F) < 0 ↔ a < 0 := by
    cases a with
    | ofNat n =>
      cases n with
      | zero => change ((0:Int):F) < 0 ↔ (0:Int) < 0; rw [Lean.Grind.Ring.intCast_zero]; grind
      | succ n => have := pos n; change ((↑n + 1 : Int):F) < 0 ↔ _; grind
    | negSucc n =>
      change ((-(↑n + 1) : Int):F) < 0 ↔ _
      rw [Lean.Grind.Ring.intCast_neg]
      have := pos n
      grind
  have z : (a:F) = 0 ↔ a = 0 := by
    rw [IsCharP.intCast_eq_zero_iff 0,Int.natCast_zero,Int.emod_zero]
  simp only [sign,Sign.ofInt,eq,z]

def ringOps (F : Type) [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] : Ring (ops F) where
  sgn := sign
  add a b := (Lean.Grind.Ring.intCast_add a b).symm
  mul a b := (Lean.Grind.Ring.intCast_mul a b).symm
  sign := sg_cast
  sign_mul := sg_mul
  equal a b := by simp only [ops,sign]; split <;> grind
  less a b := by simp only [ops,sign]; split <;> grind
  add_zero := by simp [ops,Lean.Grind.Ring.intCast_zero,Semiring.add_zero]
  zero_add := by simp [ops,Lean.Grind.Ring.intCast_zero,AddCommMonoid.zero_add]
  zero_mul := by simp [ops,Lean.Grind.Ring.intCast_zero,Semiring.zero_mul]
  mul_zero := by simp [ops,Lean.Grind.Ring.intCast_zero,Semiring.mul_zero]
  mul_one := by simp [ops,Lean.Grind.Ring.intCast_one,Semiring.mul_one]
  mul_left := by simp only [ops]; intros; grind
  mul_add := by simp only [ops]; intros; grind
  add_mul := by simp only [ops]; intros; grind
  mul_assoc := by simp only [ops]; intros; grind
  add_pairs := by simp only [ops]; intros; grind

end EH26.Sweep.Scalar.Field.Uni

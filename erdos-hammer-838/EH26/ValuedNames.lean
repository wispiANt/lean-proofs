module

public import EH26.ValuedSort

/-! A bounded, effective list of names for final segments, and the
formula for truth near a named edge. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

variable (v : Valuation F G) (a : State F G) (k : Kind)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem eval_both (p q : Formula) : eval v a (.both p q) ↔ eval v a p ∧ eval v a q := Iff.rfl
omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem eval_neg (p : Formula) : eval v a (.neg p) ↔ ¬eval v a p := Iff.rfl
theorem eval_changes (p q : Formula) : eval v a (changes p q) ↔ eval v a p ≠ eval v a q := by
  simp only [changes,eval_both,eval_neg,ne_eq,eq_iff_iff]; grind

theorem segment_eq (p : Formula) (n : Nat) :
    onLine v a k (segment k p n) = Edge.cut (onLine v a k p) n := by
  induction n with
  | zero =>
    funext x
    exact propext (iff_of_true rfl trivial)
  | succ n ih =>
    funext x
    apply propext
    change eval v _ _ ↔ Variation.Reaches _ _ _
    simp only [segment,bind_iff,eval_both,le01_iff,eval_changes,(use3 v a k _ _ _ p).1,
      (use3 v a k _ _ _ p).2,(use3 v a k _ _ _ (segment k p n)).1]
    rw [Variation.Reaches]
    constructor
    · rintro ⟨z,h,y,l,d,b⟩
      exact ⟨y,z,l,h,d,(Iff.of_eq (congrFun ih y)).mp b⟩
    rintro ⟨y,z,l,h,d,b⟩
    exact ⟨z,h,y,l,d,(Iff.of_eq (congrFun ih y)).mpr b⟩

theorem near_iff (s p : Formula) :
    eval v a (near k s p) ↔ Edge.Near (onLine v a k s) (onLine v a k p) := by
  simp only [near,bind_iff,eval_both,le01_iff,eval_neg,use2,Edge.Near,onLine]
  apply exists_congr
  intro z
  grind

end EH26.Valued

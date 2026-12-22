module

public import EH26.Bind51

/-! Natural value lookup for a named scalar, with the zero
convention of the mixed language. Group constants are parameters and
do not need representatives in the field context. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Cells Cell48 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {K X : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {A : Params K} {E : X → Env K}
  {f : X → K}

theorem natural_lookup (x : K) : Valued.value (Natural.value K) x = val x := by
  by_cases z : x = 0
  · subst x
    simp [Valued.value,Natural.val,Lean.Grind.AddCommGroup.neg_zero,Lean.Grind.Preorder.lt_irrefl]
  rw [Valued.value,if_neg z]
  rfl

theorem Fn.valEq (hf : Fn A E f) (a : Group K) : Def A E (fun x => val (f x) = a) := by
  apply hf.bind (fun _ z => val z = a)
  apply atom (.both (.neg (.cmp (.val (.var 0 0 0)) (.var 0)))
    (.neg (.cmp (.var 0) (.val (.var 0 0 0))))) (fun _ => a)
  intro x
  change val x.2 = a ↔ ¬ Valued.value (Natural.value K) x.2 < a ∧
    ¬ a < Valued.value (Natural.value K) x.2
  rw [natural_lookup]
  grind

theorem Fn.valLt (hf : Fn A E f) (a b : Group K) :
    Def A E (fun x => val (f x) + a < b) := by
  apply hf.bind (fun _ z => val z + a < b)
  apply atom (.cmp (.plus (.val (.var 0 0 0)) (.var 0)) (.var 1))
    (fun i => if i = 0 then a else b)
  intro x
  change val x.2 + a < b ↔ Valued.value (Natural.value K) x.2 + a < b
  rw [natural_lookup]

end EH26.Frame.Local51

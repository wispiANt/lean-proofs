module

public import EH26.Slots68Entries

@[expose] public section
namespace EH26.Frame.Shape68
variable {A B : Type} {c a : Nat}
  (C : Syntax60.Cert A B) (code : B → Fin c) (rows : Slots68.Rows c a)

def check : Bool :=
  rows.oldCommon.length == C.recipe.oldCommon && rows.common.length == C.size &&
  C.l.new.all fun y =>
    (rows.oldLocal (code y)).length == C.recipe.oldLocal &&
    (rows.column (code y)).length == C.layout.dim y &&
    C.l.new.all fun z =>
      (rows.optionCol (code y) (code z)).length == C.layout.dim z &&
      (rows.optionQ (code y) (code z)).length == C.size

theorem sound (ok : check C code rows = true) : Slots68.Shape C code rows := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have ht := fun y => ok.2 y (C.l.allB y)
  exact ⟨ok.1.1,fun y => (ht y).1.1,ok.1.2,fun y => (ht y).1.2,
    fun y z => ((ht y).2 z (C.l.allB z)).1,fun y z => ((ht y).2 z (C.l.allB z)).2⟩

end EH26.Frame.Shape68

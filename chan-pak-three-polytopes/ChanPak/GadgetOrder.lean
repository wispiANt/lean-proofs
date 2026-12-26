module

public import ChanPak.GadgetSplit

@[expose] public section


/-! The two ordinal-sum refinements used in Chan–Pak Lemma 7.3.
The parameter Z is Unit with the new mark present, Empty after deleting it. -/
noncomputable section
open scoped Classical
open Order Sum OrderDual
namespace ChanPak.Gadget

inductive Node (H J : Marked) (Z : Type)
  | mark (z : Z)
  | left (i : Rest H)
  | right (j : Rest J)
  | pivot
  | bridge

open Node
variable {H J : Marked} {Z : Type}

abbrev Before (H J : Marked) (Z : Type) := (Z ⊕ H.carrierᵒᵈ) ⊕ₗ (Unit ⊕ₗ Rest J)
abbrev After (H J : Marked) (Z : Type) := (Z ⊕ (Rest H)ᵒᵈ) ⊕ₗ (Unit ⊕ₗ J.carrier)

def before : Node H J Z → Before H J Z
  | mark z => toLex (inl (inl z))
  | left i => toLex (inl (inr (toDual i.val)))
  | right j => toLex (inr (toLex (inr j)))
  | pivot => toLex (inr (toLex (inl ())))
  | bridge => toLex (inl (inr (toDual H.mark)))

def after : Node H J Z → After H J Z
  | mark z => toLex (inl (inl z))
  | left i => toLex (inl (inr (toDual i)))
  | right j => toLex (inr (toLex (inr j.val)))
  | pivot => toLex (inr (toLex (inl ())))
  | bridge => toLex (inr (toLex (inr J.mark)))

theorem before_bij : Function.Bijective (before (H:=H) (J:=J) (Z:=Z)) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [before,Subtype.ext_iff]
    · rename_i i; exact i.property
    · rename_i i; exact Ne.symm i.property
  · intro x
    obtain ⟨(z|i)|t,rfl⟩ := toLex.surjective x
    · exact ⟨mark z,rfl⟩
    · by_cases hi : ofDual i = H.mark
      · exact ⟨bridge,by rw [← show toDual H.mark = i from congrArg toDual hi.symm]; rfl⟩
      · exact ⟨left ⟨_,hi⟩,rfl⟩
    · obtain ⟨(_|j),rfl⟩ := toLex.surjective t
      · exact ⟨pivot,rfl⟩
      · exact ⟨right j,rfl⟩

private theorem after_bij : Function.Bijective (after (H:=H) (J:=J) (Z:=Z)) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [after,Subtype.ext_iff]
    · rename_i i; exact i.property
    · rename_i i; exact Ne.symm i.property
  · intro x
    obtain ⟨(z|i)|t,rfl⟩ := toLex.surjective x
    · exact ⟨mark z,rfl⟩
    · exact ⟨left (ofDual i),rfl⟩
    · obtain ⟨(_|j),rfl⟩ := toLex.surjective t
      · exact ⟨pivot,rfl⟩
      · by_cases hj : j = J.mark
        · exact ⟨bridge,by rw [hj]; rfl⟩
        · exact ⟨right ⟨_,hj⟩,rfl⟩

instance [Fintype Z] : Fintype (Node H J Z) :=
  Fintype.ofEquiv (Before H J Z) (Equiv.ofBijective before before_bij).symm

variable [PartialOrder Z]
instance : PartialOrder (Node H J Z) :=
  PartialOrder.lift (fun x => (before x,after x)) (fun _ _ h => before_bij.1 (congrArg Prod.fst h))

theorem le_iff (x y : Node H J Z) : x ≤ y ↔ before x ≤ before y ∧ after x ≤ after y := Iff.rfl

private theorem cannot {P : Marked} (i : Rest P) : ¬i.val ≤ P.mark :=
  fun h => i.property (P.minimal.eq_of_le h)

theorem count_nodes [Fintype Z] :
    linearExtensionCount (Node H J Z) =
      linearExtensionCount (Before H J Z) + linearExtensionCount (After H J Z) := by
  apply split_count (Equiv.ofBijective before before_bij) (Equiv.ofBijective after after_bij)
    bridge pivot (by simp) (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inr_le_inr_iff.mpr (Sum.Lex.inl_le_inr _ _))
    (fun x y h => ((le_iff x y).mp h).1) (fun x y h => ((le_iff x y).mp h).2)
  all_goals
    intro x y
    cases x <;> cases y <;>
      simp [le_iff, Equiv.ofBijective_apply, before, after,
        cannot]

end ChanPak.Gadget

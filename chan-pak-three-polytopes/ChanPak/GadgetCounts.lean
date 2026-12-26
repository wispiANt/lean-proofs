module

public import ChanPak.GadgetOrder
public import ChanPak.Posets

@[expose] public section


/-! Exact counts in the quotient comparator, with or without its mark. -/
noncomputable section
open Order Sum
open scoped Classical
namespace ChanPak.Gadget
open Node
variable (H J : Marked)

def pair : Marked where
  carrier := Node H J Unit
  mark := mark ()
  minimal := by
    rintro (_|_|_|_|_) <;> simp [le_iff,before,after]

private def embed : Node H J (Fin 0) → {a : Node H J Unit // a ≠ mark ()}
  | mark j => Fin.elim0 j
  | left i => ⟨(left i : Node H J Unit), by simp⟩
  | right j => ⟨(right j : Node H J Unit), by simp⟩
  | pivot => ⟨(pivot : Node H J Unit), by simp⟩
  | bridge => ⟨(bridge : Node H J Unit), by simp⟩

private def deletion : Node H J (Fin 0) ≃o {a : Node H J Unit // a ≠ mark ()} := by
  refine OrderIso.ofBijective (embed H J) ⟨?_, ?_⟩ ?_
  · intro x y h
    have k : ((embed H J x).val : Node H J Unit) = (embed H J y).val := congrArg Subtype.val h
    cases x <;> cases y <;> first | exact (Fin.elim0 ‹Fin 0›) | simp [embed] at k ⊢
    all_goals cases k; rfl
  · rintro ⟨x,h⟩
    change Node H J Unit at x
    cases x with
    | mark z => exact (h rfl).elim
    | left i => exact ⟨left i, rfl⟩
    | right j => exact ⟨right j, rfl⟩
    | pivot => exact ⟨pivot, rfl⟩
    | bridge => exact ⟨bridge, rfl⟩
  · intro x y
    change @LE.le (Node H J Unit) _ (embed H J x).val (embed H J y).val ↔ x ≤ y
    rw [le_iff, le_iff]
    cases x <;> cases y <;> first | exact (Fin.elim0 ‹Fin 0›) | simp [embed,before,after]

theorem size_pos (P : Marked) : 0 < size P := by
  have : Nonempty P.carrier := ⟨P.mark⟩
  exact Fintype.card_pos

theorem size_pair : size (pair H J) = size H + size J + 1 := by
  change Fintype.card (Node H J Unit) = _
  rw [Fintype.card_congr (Equiv.ofBijective before before_bij)]
  change Fintype.card ((Unit ⊕ H.carrierᵒᵈ) ⊕ₗ (Unit ⊕ₗ Rest J)) = _
  rw [Fintype.card_congr toLex.symm, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_congr (toLex (α := Unit ⊕ Rest J)).symm, Fintype.card_sum, card_rest,
    Fintype.card_unit, Fintype.card_congr OrderDual.toDual.symm]
  have := size_pos J
  unfold size at *
  omega

private theorem formula (Z : Type) [PartialOrder Z] [Fintype Z] [Subsingleton Z] :
    linearExtensionCount (Node H J Z) =
      (Fintype.card Z + size H).choose (Fintype.card Z) * count H * deleted J +
      (Fintype.card Z + (size H - 1)).choose (Fintype.card Z) * deleted H * count J := by
  rw [count_nodes]
  unfold Before After
  simp only [linearExtensionCount_lexSum, linearExtensionCount_sum,
    linearExtensionCount_orderDual, linearExtensionCount_of_subsingleton Unit,
    linearExtensionCount_of_subsingleton Z, one_mul, mul_one, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (OrderDual.toDual (α := H.carrier)).symm,
    Fintype.card_congr (OrderDual.toDual (α := Rest H)).symm, card_rest]
  rfl

theorem count_pair : count (pair H J) =
    (size H + 1) * count H * deleted J + size H * deleted H * count J := by
  have h := size_pos H
  change linearExtensionCount (Node H J Unit) = _
  rw [formula, Fintype.card_unit, Nat.choose_one_right, Nat.choose_one_right,
    show 1 + (size H - 1) = size H by omega, Nat.add_comm 1]

theorem deleted_pair : deleted (pair H J) = count H * deleted J + deleted H * count J := by
  change linearExtensionCount {a : Node H J Unit // a ≠ mark ()} = _
  rw [← (deletion H J).linearExtensionCount_eq, formula]
  simp

end ChanPak.Gadget

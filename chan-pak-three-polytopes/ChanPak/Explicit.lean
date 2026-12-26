module

public import ChanPak.Posets
public import ChanPak.SystemsBasic

@[expose] public section


/-! The padding map inspects only the two sizes. The same map preserves the marked
deletion count even if deleting the original mark leaves the empty poset. -/
namespace ChanPak
noncomputable section
open scoped Classical

def padded (P : Marked) (m : ℕ) : Marked := adjoinTop^[m - size P] P

theorem padded_spec (P : Marked) (m : ℕ) (h : size P ≤ m) :
    size (padded P m) = m ∧ count (padded P m) = count P ∧ deleted (padded P m) = deleted P := by
  have aux (n : ℕ) : size (adjoinTop^[n] P) = size P + n ∧
      count (adjoinTop^[n] P) = count P ∧ deleted (adjoinTop^[n] P) = deleted P := by
    induction n with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', size_adjoinTop, count_adjoinTop, deleted_adjoinTop]
      exact ⟨congrArg Nat.succ ih.1, ih.2⟩
  simpa only [padded, Nat.add_sub_of_le h] using aux (m-size P)

def indexing (P Q : Marked) :
    Fin (2*padSize P Q) ≃ Idx (padded P (padSize P Q)) (padded Q (padSize P Q)) :=
  (Fintype.equivFinOfCardEq (card_idx _ _ _ (le_max_left _ _)
    (padded_spec _ _ (le_trans (le_max_left _ _) (le_max_right _ _))).1
    (padded_spec _ _ (le_trans (le_max_right _ _) (le_max_right _ _))).1)).symm
end
end ChanPak

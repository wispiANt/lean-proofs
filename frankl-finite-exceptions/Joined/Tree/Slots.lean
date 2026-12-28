module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

/-- Cyclic recipients for the first group of designated repeats in
one of the halves in §25.3(a). For fewer marks than rows, each
recipient gets at most one of the marked repeats. -/
theorem cyclic_marked_slots (marks rows recipient : ℕ) :
    ((range marks).filter fun i => i % rows = recipient).card ≤ marks / rows + 1 := by
  classical
  rw [← card_range (marks / rows + 1)]
  refine card_le_card_of_injOn (fun i => i / rows) ?_ ?_
  · intro i hi
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi'.le))
  · intro i hi j hj hij
    change i / rows = j / rows at hij
    have hm := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    calc
      i = i % rows + rows * (i / rows) := (Nat.mod_add_div _ _).symm
      _ = j % rows + rows * (j / rows) := by rw [hm, hij]
      _ = j := Nat.mod_add_div _ _

/-- At total offset `z`, the two top groups together have exactly
the number of available free inside and outside slots. Each outside
designation occupies one slot in each group. -/
theorem complementary_free_slots (r K g t u N z : ℤ)
    (hg : r * g = N + t + u) :
    t + r * K - (t - z) = r * K + z ∧
    r * g - z - 2 * (t + u - z) = N - (t + u - z) := by
  constructor <;> linarith

end WindowTree

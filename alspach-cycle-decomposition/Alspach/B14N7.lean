module

public import Alspach.B14Tables

@[expose] public section

namespace Alspach.B14.N7

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def batch0 : Table 7 := [
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]],
  [[0, 1, 2, 3], [0, 2, 6, 5], [0, 6, 3, 4], [1, 3, 5], [1, 4, 6], [2, 4, 5]],
  [[0, 1, 2, 3, 4, 5], [0, 3, 6], [0, 2, 4], [1, 3, 5], [1, 4, 6], [2, 5, 6]],
  [[0, 1, 2, 3, 4, 5, 6], [0, 2, 5, 3], [0, 5, 1, 4], [1, 3, 6], [2, 4, 6]],
  [[0, 1, 2, 3, 4, 5, 6], [3, 6, 1, 4, 2, 5, 0], [0, 2, 6, 4], [1, 3, 5]],
  [[0, 1, 2, 3, 4, 5, 6], [2, 6, 1, 3, 5, 0, 4], [0, 3, 6, 4, 1, 5, 2]]
]
private theorem batch0_ok : Checked batch0 := checked_of_all (by decide +kernel)

def certificates : Table 7 := batch0 ++ ([])
theorem complete : ancestorLists 7 = lengths certificates := by
  apply beq_iff_eq.1
  decide +kernel

theorem certified : Checked certificates :=
  checked_append batch0_ok (checked_nil)

theorem exists_decomp {M : List ℕ} (h : IsAncestor 7 M) :
    ∃ cs : List (List (Fin 7)), IsCycleDecomp (SimpleGraph.completeGraph _) cs ∧ (cs.map List.length).Perm M := by
  obtain ⟨cs, he, hp⟩ := decomposition complete certified h
  exact ⟨cs, (isCycleDecomp_complete_iff _).2 he, hp⟩

end Alspach.B14.N7

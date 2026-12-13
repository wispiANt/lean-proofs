module

public import Alspach.B14Tables

@[expose] public section

namespace Alspach.B14.N8

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def batch0 : Table 8 := [
  [[0, 2, 6], [0, 4, 3], [0, 5, 7], [2, 5, 1], [2, 4, 7], [1, 4, 6], [1, 3, 7], [3, 5, 6]],
  [[0, 2, 1, 5], [2, 5, 7, 4], [2, 7, 0, 6], [0, 3, 4], [1, 4, 6], [1, 3, 7], [3, 5, 6]],
  [[0, 2, 5, 7], [0, 5, 3, 6], [0, 3, 7, 4], [2, 7, 1, 4], [3, 4, 6, 1], [1, 2, 6, 5]],
  [[2, 7, 0, 4, 3, 1], [2, 4, 6], [0, 2, 5], [0, 3, 6], [1, 4, 7], [1, 5, 6], [3, 5, 7]],
  [[2, 5, 0, 6, 4, 3, 1, 7], [0, 2, 6, 3], [0, 4, 7], [1, 2, 4], [1, 5, 6], [3, 5, 7]],
  [[1, 2, 4, 6, 3, 0, 7, 5], [0, 2, 6, 5], [0, 6, 1, 4], [2, 5, 3, 7], [1, 3, 4, 7]],
  [[3, 4, 7, 1, 6, 2, 0, 5], [1, 3, 6, 5, 7, 2, 4], [0, 3, 7], [2, 1, 5], [0, 4, 6]],
  [[3, 5, 0, 6, 1, 4, 2, 7], [3, 6, 4, 0, 2, 5, 7, 1], [0, 3, 4, 7], [1, 2, 6, 5]],
  [[0, 7, 5, 6, 2, 1, 3, 4], [4, 7, 1, 5, 2, 0, 3, 6], [0, 5, 3, 7, 2, 4, 1, 6]]
]
private theorem batch0_ok : Checked batch0 := checked_of_all (by decide +kernel)

def certificates : Table 8 := batch0 ++ ([])
theorem complete : ancestorLists 8 = lengths certificates := by
  apply beq_iff_eq.1
  decide +kernel

theorem certified : Checked certificates :=
  checked_append batch0_ok (checked_nil)

theorem exists_decomp {M : List ℕ} (h : IsAncestor 8 M) :
    ∃ cs : List (List (Fin 8)), IsDecomp (evenEdges 8) cs ∧ (cs.map List.length).Perm M := by
  exact decomposition complete certified h

end Alspach.B14.N8

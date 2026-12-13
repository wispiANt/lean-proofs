module

public import Alspach.B14Tables

@[expose] public section

namespace Alspach.B14.N6

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def batch0 : Table 6 := [
  [[0, 2, 4], [0, 3, 5], [1, 2, 5], [1, 3, 4]],
  [[1, 3, 4, 0, 2, 5], [0, 3, 5], [1, 2, 4]],
  [[2, 5, 3, 0, 4, 1], [1, 5, 0, 2, 4, 3]]
]
private theorem batch0_ok : Checked batch0 := checked_of_all (by decide +kernel)

def certificates : Table 6 := batch0 ++ ([])
theorem complete : ancestorLists 6 = lengths certificates := by
  apply beq_iff_eq.1
  decide +kernel

theorem certified : Checked certificates :=
  checked_append batch0_ok (checked_nil)

theorem exists_decomp {M : List ℕ} (h : IsAncestor 6 M) :
    ∃ cs : List (List (Fin 6)), IsDecomp (evenEdges 6) cs ∧ (cs.map List.length).Perm M := by
  exact decomposition complete certified h

end Alspach.B14.N6

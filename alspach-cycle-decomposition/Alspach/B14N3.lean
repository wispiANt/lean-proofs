module

public import Alspach.B14Tables

@[expose] public section

namespace Alspach.B14.N3

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def batch0 : Table 3 := [
  [[0, 1, 2]]
]
private theorem batch0_ok : Checked batch0 := checked_of_all (by decide +kernel)

def certificates : Table 3 := batch0 ++ ([])
theorem complete : ancestorLists 3 = lengths certificates := by
  apply beq_iff_eq.1
  decide +kernel

theorem certified : Checked certificates :=
  checked_append batch0_ok (checked_nil)

theorem exists_decomp {M : List ℕ} (h : IsAncestor 3 M) :
    ∃ cs : List (List (Fin 3)), IsCycleDecomp (SimpleGraph.completeGraph _) cs ∧ (cs.map List.length).Perm M := by
  obtain ⟨cs, he, hp⟩ := decomposition complete certified h
  exact ⟨cs, (isCycleDecomp_complete_iff _).2 he, hp⟩

end Alspach.B14.N3

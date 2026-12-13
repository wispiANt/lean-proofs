module

public import Alspach.B14N14Batch0
public import Alspach.B14N14Batch1
public import Alspach.B14N14Batch2
public import Alspach.B14N14Batch3
public import Alspach.B14N14Batch4
public import Alspach.B14N14Batch5
public import Alspach.B14N14Batch6
public import Alspach.B14N14Batch7
public import Alspach.B14N14Batch8
public import Alspach.B14N14Batch9
public import Alspach.B14N14Batch10
public import Alspach.B14N14Batch11
public import Alspach.B14N14Batch12
public import Alspach.B14N14Coverage3
public import Alspach.B14N14Coverage4
public import Alspach.B14N14Coverage5
public import Alspach.B14N14Coverage6
public import Alspach.B14N14Coverage7
public import Alspach.B14N14Coverage8
public import Alspach.B14N14Coverage9
public import Alspach.B14N14Coverage10
public import Alspach.B14N14Coverage11
public import Alspach.B14N14Coverage12
public import Alspach.B14N14Coverage13
public import Alspach.B14N14Coverage14
public import Alspach.B14Tables

@[expose] public section

namespace Alspach.B14.N14

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def certificates : Table 14 := batch0 ++ (batch1 ++ (batch2 ++ (batch3 ++ (batch4 ++ (batch5 ++ (batch6 ++ (batch7 ++ (batch8 ++ (batch9 ++ (batch10 ++ (batch11 ++ (batch12 ++ ([])))))))))))))
theorem complete : ancestorLists 14 = lengths certificates := by
  rw [ancestorLists14_eq]
  change [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].flatMap ancestorGroup14 = _
  simp only [List.flatMap_cons, List.flatMap_nil, cover3, cover4, cover5, cover6, cover7, cover8, cover9, cover10, cover11, cover12, cover13, cover14]
  apply beq_iff_eq.1
  decide +kernel

theorem certified : Checked certificates :=
  checked_append batch0_ok (checked_append batch1_ok (checked_append batch2_ok (checked_append batch3_ok (checked_append batch4_ok (checked_append batch5_ok (checked_append batch6_ok (checked_append batch7_ok (checked_append batch8_ok (checked_append batch9_ok (checked_append batch10_ok (checked_append batch11_ok (checked_append batch12_ok (checked_nil)))))))))))))

theorem exists_decomp {M : List ℕ} (h : IsAncestor 14 M) :
    ∃ cs : List (List (Fin 14)), IsDecomp (evenEdges 14) cs ∧ (cs.map List.length).Perm M := by
  exact decomposition complete certified h

end Alspach.B14.N14

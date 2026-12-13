module

public import Alspach.SM9Data0
public import Alspach.SM9Data1
public import Alspach.SM9Data2
public import Alspach.SM9Data3
public import Alspach.SM9Data4
public import Alspach.SM9Data5
public import Alspach.SM9Data6
public import Alspach.SM9Data7
public import Alspach.SM9Data8
public import Alspach.SM9Data9
public import Alspach.SM9Data10
public import Alspach.SM9Data11
public import Alspach.SM9Data12
public import Alspach.SM9Data13
public import Alspach.SM9Data14
public import Alspach.SM9Data15
public import Alspach.SM9Data16
public import Alspach.SM9Data17
public import Alspach.SM9Data18
public import Alspach.SM9Data19

@[expose] public section

namespace Alspach.SM9

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def certificates : List (List (List (Fin 9))) :=
  batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19

theorem table_complete : SM8.admissibleLists 9 = certificates.map (List.map List.length) := by
  apply beq_iff_eq.1
  decide +kernel

theorem table_checked : certificates.all (check 9 (completeEdges (Fin 9))) = true := by
  simp only [certificates, List.all_append, batch0_checked, batch1_checked, batch2_checked, batch3_checked, batch4_checked, batch5_checked, batch6_checked, batch7_checked, batch8_checked, batch9_checked, batch10_checked, batch11_checked, batch12_checked, batch13_checked, batch14_checked, batch15_checked, batch16_checked, batch17_checked, batch18_checked, batch19_checked, Bool.and_self]

theorem thm1 : Thm1 9 := by
  intro M hM
  obtain ⟨L, hL, hp⟩ := SM8.mem_admissibleLists hM
  rw [table_complete] at hL
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hL
  exact (MDecomp.of_odd (by decide : Odd (Fintype.card (Fin 9)))
    (isDecomp_of_check (List.all_eq_true.1 table_checked cs hcs)) rfl).of_perm hp

end Alspach.SM9

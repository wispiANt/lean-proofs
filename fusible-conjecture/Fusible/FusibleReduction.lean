module

public import Fusible.RunCellVisit
public import Fusible.IntBaseProof

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB

/-- The catalog target with the eight remaining hypotheses of the every-band
route. The integer-base, operand-table and clock theorems are supplied here. -/
theorem conj_7_1_of_remaining (i1 : Item1) (i2 : Item2) (i4 : Item4)
    (r1 : GradeRun1) (mg : GradeMidGrid) (md : GradeMidDirect) (mc : GradeMidCross)
    (tl : GradeTail) (x y q : ℚ) (n : ℕ) (fus_x : IsFusible x) (fus_y : IsFusible y)
    (lt : x < y) (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y - x
    let ℓ (n : ℕ) := y + 1 - m / 2 ^ n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n + 1)) →
      IsFusible (2*q-1-x-(2-1/2^n)*m) := by
  intro m ℓ hq hmem
  have iv : InIv x y q n := ⟨fus_x, fus_y, lt, nmem_Ioo, hmem⟩
  exact (IB.conj_7_1_everyband_ib i1 i2 (item3_of_grades r1 mg md mc tl) i4 iv hq).1

end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_of_remaining

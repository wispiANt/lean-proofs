module

public import Fusible.AlignedWDL
public import Fusible.MD

@[expose] public section

/-! # Merge : AlignedWDL + MD on one project

`conj_below_13_4_merged`: 7.1 with heights for every fusible `q < 13/4` from the one-step star premise
(`StarStepBand`, AlignedWDL), the low-row residual (`LowRowsResidual`, MD) and `BaseBand`. -/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section

theorem conj_below_13_4_merged (step : Band.StarStepBand) (res : MD.LowRowsResidual)
    (base : Band.BaseBand) {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q)
    (hlt : q < 13/4) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  MD.conj_below_13_4_md (Band.starLeaf_of_step step) res base iv hq hlt

end

#print axioms conj_below_13_4_merged
end FusibleNumber.TheoremC.HeightBridge

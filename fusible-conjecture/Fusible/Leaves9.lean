module

public import Fusible.Leaves7
public import Fusible.LeafJointSmall
public import Fusible.LeafRectLag
public import Fusible.LeafHeadAtL
public import Fusible.LeafTwoArmWalk
public import Fusible.LeafChains
public import Fusible.LeafLimitTrace
public import Fusible.LeafLargerWitness
public import Fusible.LeafMovedWalk
public import Fusible.LeafRunArith
public import Fusible.LeafHeadParts
public import Fusible.LeafSplitWindow
public import Fusible.LeafStageFloors2
public import Fusible.LeafUHold
public import Fusible.LeafColumnResolves

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves9
noncomputable section

/-! ## Column walk

* HeadWalk = `LeafMovedWalk`'s `headWalk_of_rows`: the head row from `LeafHeadParts`
  (`headRow_of_pos`: LamEdge proved, HeadLag and RhoSide proved at lag 0, open at a positive lag),
  the moved rows from `LeafRunArith` (`movedRows_of_shift`: run walk carrier and displacement formula
  compiled, ShiftRows open). The overstrong MovedWalk is gone.
* FixedTrace from `LeafTwoArmWalk`'s `fixedTrace` under `FixedChain`.
* The limit change as `LeafLargerWitness`'s `limitCellSplit`: ResetGain, ResetTraceSplit,
  LargerWitness and AmpBand all proved, so only FixedTrace is an input.
* JointLanding: case 1 from `LeafLimitTrace`'s `smallerFirst_chain` (FixedChain and the proved
  ResetGain; SmallEdge and LimitTrace gone), case 2 proved (`LeafJointSmall`), case 3 `LeafRectLag`'s `threeShifts` (RectLag proved) with RunRemoval from
  `LeafTwoArmWalk`'s `runRemoval` under `RemovalChain`.
* HeadAtL from `ExitBelowV` (`LeafHeadAtL`). -/
theorem walk_leaves9 (hlag : Leaf_headparts.HeadLagPos) (hrho : Leaf_headparts.RhoSidePos)
    (sr : Leaf_runarith.ShiftRows) (fc : Leaf_twoarmwalk.FixedChain)
    (rc : Leaf_twoarmwalk.RemovalChain) (eb : Leaf_headatl.ExitBelowV) : Integration.Walk :=
  Leaves7.walk_leaves7
    (Leaf_movedwalk.headWalk_of_rows (Leaf_headparts.headRow_of_pos hlag hrho)
      (Leaf_runarith.movedRows_of_shift sr))
    (Leaf_largerwitness.limitCellSplit (Leaf_twoarmwalk.fixedTrace fc))
    (Leaf_jointtrace.jointLanding
      (Leaf_limittrace.smallerFirst_chain fc Leaf_largerwitness.resetGain)
      Leaf_jointsmall.pairAmp Leaf_jointsmall.witness Leaf_jointsmall.noRun
      Leaf_jointsmall.shortRun (Leaf_rectlag.threeShifts (Leaf_twoarmwalk.runRemoval rc)))
    (Leaf_headatl.headAtL eb)

/-! ## Roof steps: no binder left

`LeafSplitWindow`'s `roofStepsW_of` (the legal splits with SplitWindow proved at the caller, slot
`RoofStepsW`), with `LeafStageFloors2`'s VFloorPred, UFloorLimit and TranslateArm, `LeafUHold`'s UHold,
`LeafColumnResolves`'s StageGrid and ColumnResolves, and `LeafStageMoves`'s StageMoves. -/
theorem roofStepsW_proved : Leaf_splitwindow.RoofStepsW :=
  Leaf_splitwindow.roofStepsW_of Leaf_stagefloors2.vFloorPred_proved
    Leaf_stagefloors2.uFloorLimit_proved Leaf_stagefloors2.translateArm_proved
    Leaf_uhold.uHold_proved Leaf_columnresolves.stageGrid_proved
    Leaf_stagemoves.stageMoves_proved Leaf_columnresolves.columnResolves_proved

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves9

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves9.walk_leaves9
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves9.roofStepsW_proved

module

public import Fusible.Leaves5
public import Fusible.LeafLimitCell
public import Fusible.LeafJointLanding
public import Fusible.LeafOneMoveAt
public import Fusible.LeafLowerEdge

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves6
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State roof refAt k0)
open CWDouble (Mid Cond)
noncomputable section

/-! ## LimitMoveCell and OneLimitAt from one input

`Leaf_limitmove.LimitMoveCell` (State) and `Leaves5.OneLimitAt` (Mid) were
two binders: the same step, with neither implying the other in Lean.
`LeafLimitCell` proves `LimitMoveCell` from `Leaf_limitcell.LimitCell` (`limitMoveCell`). The
theorem below proves `OneLimitAt` from the same `LimitCell`, through the leaf's `limitAt` (the move
from the visited cell, read back from any real start). So both binders are replaced by `LimitCell`. -/

/-- `Leaves5.OneLimitAt` from `Leaf_limitcell.LimitCell` (τ gains two, one is asked; the restored
exception is dropped). -/
theorem oneLimitAt_of_cell (cell : Leaf_limitcell.LimitCell) : Leaves5.OneLimitAt := by
  intro P v X V r n D l H k data hk kD x y arms dx gy hgy R m re j0 cond
  obtain ⟨m', re', a, -, b, t⟩ :=
    Leaf_limitcell.limitAt cell data hk (lt_of_lt_of_le kD data.start) arms dx hgy m re j0 cond
  exact ⟨m', re', a, b, by linarith⟩

/-- `LeafOneMoveAt`'s input `OneLimitCell` also follows from `LimitCell`, so that leaf needs no
binder of its own (compatibility check; `oneMoveAt` is Leaves5's). -/
theorem oneLimitCell_of_cell (cell : Leaf_limitcell.LimitCell) : Leaf_onemoveat.OneLimitCell :=
  Leaf_onemoveat.oneLimitCell_of (Leaves5.oneMoveAt (oneLimitAt_of_cell cell))

/-- **Column walk** on four leaves: `HeadWalk`, `LimitCell`,
`JointTrace` and `HeadAtL`. -/
theorem walk_leaves6 (hw : Leaf_initialwalk.HeadWalk) (cell : Leaf_limitcell.LimitCell)
    (tr : Leaf_jointlanding.JointTrace) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  Leaves5.walk_leaves5 hw (Leaf_limitcell.limitMoveCell cell) (oneLimitAt_of_cell cell)
    (Leaf_jointlanding.jointLanding tr) atL

/-! ## LowerEdgeFirst from EarlyEdge -/

/-- `LowerEdgeFirst` from `LeafLowerEdge`'s `EarlyEdge`,
through `CutPull`'s `LowerEdge` (`Leaf_loweredge.lowerEdge_proved`). -/
theorem lowerEdgeFirst_of_early (early : Leaf_loweredge.EarlyEdge) : Leaves5.LowerEdgeFirst :=
  Leaves5.lowerEdgeFirst_of_lowerEdge (Leaf_loweredge.lowerEdge_proved early)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves6

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves6.oneLimitAt_of_cell
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves6.oneLimitCell_of_cell
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves6.walk_leaves6
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves6.lowerEdgeFirst_of_early

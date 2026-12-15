-- `LeafPrevTick`: the leaf `Shifts.PrevTick` of `Shifts`
-- ("the second is infinite by the previous tick of U"; the same step as for E = l).
module

public import Fusible.Shifts

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_prevtick
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration

/-- In a row, the upper point `U = X + b_l` lies above 2: `X ≥ Z v = v + 2·gap v > v > 2`. -/
theorem upper_gt_two {C D : ℕ} {F g P v X V : ℚ} {n l : ℕ}
    (h : Normal C P v F g n D l X V) : 2 < X + bit l := by
  have z := h.high
  unfold Z at z
  linarith [h.failed.row.band, gapOf_pos v, bit_pos l]

/-- **PrevTick.** `U = X + b_l` is exact omega (row field `exactU`) and above 2,
so the full least-grid tick to its left, `U − b_E`, is infinite rank
(`infinite_rank_previous_tick`).
The equal-depth antecedent `LeastGrid V E` is not needed. -/
theorem prevTick_proved : Shifts.PrevTick := by
  intro C D F g P v X V n l E h gu _
  exact infinite_rank_previous_tick h.exactU.1 gu (upper_gt_two h)

/-- The consumer: `EqualLiftN` from `Shifts` now rests on `StageKeep` alone. -/
theorem equalLiftN_of_stageKeep (keep : Shifts.StageKeep) : Shifts.EqualLiftN :=
  Shifts.equalLiftN_proved keep prevTick_proved

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_prevtick.upper_gt_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_prevtick.prevTick_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_prevtick.equalLiftN_of_stageKeep

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_prevtick

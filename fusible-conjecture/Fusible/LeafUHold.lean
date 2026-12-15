-- `LeafUHold`: the hypothesis UHold of `LeafStageCount`
-- proved outright.
module

public import Fusible.LeafStageCount
public import Fusible.UnconditionalOmegaNeighbors

@[expose] public section

/-! # The U roof at a finite floor

`Leaf_stagecount.UHold`: if the one-tick floor `U_{D'} − b_{D'}` of the rounded U roof
`U_{D'} = up U (b_{D'})`, `U = X + b_l`, has finite rank, then the U roof does not move at `D'`:
`U_{D'+1} = U_{D'}`.

The argument argues through the U-roof stage: a finite floor forces stage 1
("A stage z>1 leaves an infinite floor"), and stage 1 cannot move and remain
infinite. Here the same fact is proved directly, as its contrapositive:

* `up_step`: rounding up on grid `d` is the rounding on grid `d+1`, or one half tick above it;
  in the second case the finer roof is off grid `d` (least grid `d+1`).
* `floor_of_move`: if an infinite-rank `x > 2` has a moving roof at `d`, the finer roof
  `w = U_{d+1}` is infinite (`infinite_rank_round_up_unconditional`)
  with least grid `d+1`, so its full least-grid tick `w − b_{d+1}` is infinite
  (`infinite_rank_previous_tick`). That point is the floor `U_d − b_d`.
* `uHold_proved`: `U = X + b_l > 2` has infinite rank (`Fixed.exactU`), so a finite floor
  forbids the move.

Only `Fixed.exactU.1`, `Fixed.band` and `Fixed.high` are used; the other premises of `UHold`
(the column, `LeastGrid Y d`, `d < 𝓛`, the stages, `A₀` a limit) are not needed. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_uhold
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ)
open Integration (Fixed Column up)
open L_columncompare (up_bounds)
noncomputable section

/-- One rounding step: the roof on grid `d` equals the roof on grid `d+1`, or
lies one half tick `b_{d+1}` above it, and then the finer roof is off grid `d`. -/
theorem up_step (x : ℚ) (d : ℕ) :
    up x (bit d) = up x (bit (d+1)) ∨
      (up x (bit d) = up x (bit (d+1)) + bit (d+1) ∧ ¬ EnxLimit.Grid (up x (bit (d+1))) d) := by
  obtain ⟨g0, lo0, hi0⟩ := up_bounds x d
  obtain ⟨g1, lo1, hi1⟩ := up_bounds x (d+1)
  have hb : bit d = 2 * bit (d+1) := by rw [bit_succ]; ring
  have g0' := gUp g0 (Nat.le_succ d)
  have gb : EnxLimit.Grid (bit (d+1)) (d+1) := gPow (d+1) (d+1) le_rfl
  rcases lt_trichotomy (up x (bit (d+1))) (up x (bit d)) with lt | eq | gt
  · have s1 : up x (bit (d+1)) + bit (d+1) ≤ up x (bit d) := gStep g1 g0' lt
    have heq : up x (bit d) = up x (bit (d+1)) + bit (d+1) := by
      rcases s1.lt_or_eq with lt2 | eq2
      · have s2 : up x (bit (d+1)) + bit (d+1) + bit (d+1) ≤ up x (bit d) :=
          gStep (gAdd g1 gb) g0' lt2
        linarith
      · exact eq2.symm
    refine .inr ⟨heq, fun gw => ?_⟩
    have s3 : up x (bit (d+1)) + bit d ≤ up x (bit d) := gStep gw g0 lt
    linarith
  · exact .inl eq.symm
  · have s1 : up x (bit d) + bit (d+1) ≤ up x (bit (d+1)) := gStep g0' g1 gt
    linarith

/-- **A moving roof leaves an infinite floor**. If `x > 2`
has infinite rank and its roof moves at `d` (`up x b_d ≠ up x b_{d+1}`), the one-tick floor
`up x b_d − b_d` has infinite rank. -/
theorem floor_of_move {x : ℚ} {d : ℕ} (rank : InfiniteLeftRank x) (x2 : 2 < x)
    (move : up x (bit d) ≠ up x (bit (d+1))) :
    InfiniteLeftRank (up x (bit d) - bit d) := by
  obtain ⟨g1, lo1, hi1⟩ := up_bounds x (d+1)
  rcases up_step x d with hold | ⟨heq, off⟩
  · exact absurd hold move
  have rw1 : InfiniteLeftRank (up x (bit (d+1))) :=
    infinite_rank_round_up_unconditional rank g1 lo1 hi1
  have least : LeastGrid (up x (bit (d+1))) (d+1) :=
    ⟨g1, fun j hj gj => off (gUp gj (by omega))⟩
  have prev := infinite_rank_previous_tick rw1 least (by linarith)
  have hb : bit d = 2 * bit (d+1) := by rw [bit_succ]; ring
  convert prev using 1
  rw [heq, hb]
  ring

/-- **UHold**, the slot of `LeafStageCount`, proved:
a finite U floor at `D'` keeps the U roof from moving at `D'`. -/
theorem uHold_proved : Leaf_stagecount.UHold := by
  intro P v X V R Z Y b n l H p L q k s i d f _ _ _ _ _ _ fin _
  have x2 : 2 < X + bit l := by
    have := gapOf_pos v
    have := bit_pos l
    linarith [f.band, f.high]
  by_contra mv
  exact fin (floor_of_move f.exactU.1 x2 (fun h => mv h.symm))

/-- Wiring: StageCount of `LeafStageColumns` with UHold discharged. -/
theorem stageCount_of (above : Leaf_stagecount.SuccAbove) (split : Leaf_stagecount.LimitSplit)
    (grid : Leaf_stagecount.StageGrid) (vis : Leaf_stagecolumns.StageVisits) :
    Leaf_stagecolumns.StageCount :=
  Leaf_stagecount.stageCount_of above split uHold_proved grid vis

#print axioms up_step
#print axioms floor_of_move
#print axioms uHold_proved
#print axioms stageCount_of

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_uhold


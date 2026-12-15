module

public import Fusible.StrictChartGeometry
public import Fusible.RankFiveReference
public import Fusible.OrderedOmegaDerivative
public import Fusible.MatchedPrice

@[expose] public section

/-! Stop by depth, then apply rank transport along that very prefix.
Smaller Good is sufficient even when the start equals the cutoff. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

variable {x z a P : ℚ} {k p i : ℕ}

theorem least_of_exact (g : EnxLimit.Grid x (k+1)) (ng : ¬ EnxLimit.Grid x k) :
    LeastGrid x (k+1) :=
  ⟨g, fun _ lt h => ng (gUp h (Nat.le_of_lt_succ lt))⟩

theorem least_exists (fx : IsFusible x) : ∃ k, LeastGrid x k := by
  classical
  have ex : ∃ k, EnxLimit.Grid x k := ⟨hmax x, Splits.gridF fx le_rfl⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ lt => Nat.find_min ex lt⟩

/-- No occupancy or cutoff is needed to locate the stop. A positive
initial depth leaves positive depth even at a translated terminal. -/
theorem stop_of_grid (lo : 15/8 ≤ x) (g : LeastGrid x k) :
    ∃ p z, InteriorPrefix x p z ∧
      ((∃ a i, IsFusible a ∧ 1 ≤ a ∧ z = cellR a i) ∨ (15/8 ≤ z ∧ z < 2)) ∧
      (0 < k → p < k) := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k rec =>
    by_cases above : 2 ≤ x
    · by_cases bot : Bottom x
      · obtain ⟨a, i, fa, eq⟩ := bottom_iff.mp bot
        have one : 1 ≤ a := ReferenceBit.cell_base_le fa R2.one_fus (n := i)
          (by change 1+1 ≤ Theorem6.edge a i; rw [← eq]; linarith)
        exact ⟨0, x, .nil _, .inl ⟨a, i, fa, one, eq⟩, id⟩
      · obtain ⟨kp, gt⟩ := interior_grid_step above bot g
        obtain ⟨fa, one, left, right⟩ := strict_canonical_edges above (mt bottom_iff.mpr bot)
        have info := ref_scale_and_lower fa one left right gt.1
        obtain ⟨p, z, w, stop, lt⟩ := rec (k-1) (by omega) info.2 gt
        have := lt info.1
        exact ⟨p+1, z, .step above bot w, stop, by omega⟩
    · exact ⟨0, x, .nil _, .inr ⟨lo, lt_of_not_ge above⟩, id⟩

theorem prefix_le (w : InteriorPrefix x p z) : z ≤ x := by
  induction w with
  | nil => exact le_rfl
  | step above _ _ ih => exact ih.trans (T_lt (by linarith)).le

theorem rank_iff (w : InteriorPrefix x p z) (ih : IH P) (xp : x ≤ P) (i : ℕ) :
    HasLeftRank i x ↔ HasLeftRank i z := by
  induction w with
  | nil => exact Iff.rfl
  | step above inside _ rec =>
    obtain ⟨fa, _, left, right⟩ := strict_canonical_edges above (mt bottom_iff.mpr inside)
    exact Iff.trans ⟨rank_push_reference fa ih i left right xp, rank_pull_reference fa i left right⟩
      (rec ((T_lt (by linarith)).le.trans xp))

theorem stage_iff (w : InteriorPrefix x p z) (ih : IH P) (xp : x ≤ P) (b : OmegaBase) :
    OrderedOmegaDerivative b x ↔ OrderedOmegaDerivative b z := by
  induction w with
  | nil => exact Iff.rfl
  | step above inside _ rec =>
    obtain ⟨fa, _, left, right⟩ := strict_canonical_edges above (mt bottom_iff.mpr inside)
    exact (orderedOmegaDerivative_window_iff b ih fa left right xp).trans
      (rec ((T_lt (by linarith)).le.trans xp))

/-- Only inverse transport is asserted on the closed chart, including
when the old affine image differs from the actual T value. -/
theorem closed_stage {b : OmegaBase} (fa : IsFusible a) (lo : Theorem6.edge a i ≤ x)
    (hi : x ≤ Theorem6.edge a (i+1)) (stage : OrderedOmegaDerivative b (ref x a i)) :
    OrderedOmegaDerivative b x := by
  obtain ⟨legal, eq⟩ := closed_fusion lo hi
  have sp : Split x (Splits.sj a (i+1)) (ref x a i) :=
    ⟨(Splits.sj_fus fa _).1, stage.infinite 0, legal, eq⟩
  exact stage.fuse sp.swap

theorem lag_stage (w : StrictLag x p a i) (ih : IH P) (xp : x ≤ P) (b : OmegaBase) :
    ExactOrderedOmegaDerivative b x ↔ a = b.val := by
  have le := (prefix_le w.2.2).trans xp
  have small : IH (cellR a i) := fun y fy lt => ih y fy (lt.trans_le le)
  rw [ExactOrderedOmegaDerivative, stage_iff w.2.2 ih xp b,
    stage_iff w.2.2 ih xp (omegaBaseSucc b)]
  exact exact_orderedOmegaDerivative_bottom_iff b i w.1 small

theorem pure_iff (w : InteriorPrefix x p z) (ih : IH P) (xp : x ≤ P)
    (stop : (∃ a i, IsFusible a ∧ 1 ≤ a ∧ z = cellR a i) ∨ (15/8 ≤ z ∧ z < 2)) :
    (∃ a i, IsFusible a ∧ 1 ≤ a ∧ z = cellR a i) ↔ InfiniteLeftRank x := by
  constructor
  · rintro ⟨a, i, fa, one, rfl⟩
    exact fun n => (rank_iff w ih xp n).mpr
      ((orderedOmegaDerivative_bottom omegaBaseOne i fa one).infinite n)
  · intro inf
    have last : InfiniteLeftRank z := fun n => (rank_iff w ih xp n).mp (inf n)
    exact stop.resolve_right (fun low => low.2.not_ge (infinite_left_rank_ge_two last))

/-- Strict charts, including the zero-depth case. All rank, depth and terminal
claims refer to the same path. Use stage_iff for its ordered derivatives. -/
theorem chart (ih : IH P) (fx : IsFusible x) (above : 2 ≤ x) (xp : x ≤ P) :
    ∃ k p z, LeastGrid x k ∧ InteriorPrefix x p z ∧ p ≤ k ∧ LeastGrid z (k-p) ∧
      IsFusible z ∧ (∀ i, HasLeftRank i x ↔ HasLeftRank i z) ∧
      ((∃ a i, IsFusible a ∧ 1 ≤ a ∧ z = cellR a i) ∨ (15/8 ≤ z ∧ z < 2)) ∧
      ((∃ a i, IsFusible a ∧ 1 ≤ a ∧ z = cellR a i) ↔ InfiniteLeftRank x) := by
  obtain ⟨k, g⟩ := least_exists fx
  obtain ⟨p, z, w, stop, _⟩ := stop_of_grid (by linarith) g
  obtain ⟨bound, depth⟩ := w.grid g
  exact ⟨k, p, z, g, w, bound, depth, (rank_iff w ih xp 0).mp fx,
    rank_iff w ih xp, stop, pure_iff w ih xp stop⟩

theorem lag_exists (ih : IH P) (xp : x ≤ P) (inf : InfiniteLeftRank x) :
    ∃ p a i, StrictLag x p a i := by
  obtain ⟨_, p, _, _, w, _, _, _, _, _, iff⟩ :=
    chart ih (inf 0) (infinite_left_rank_ge_two inf) xp
  obtain ⟨a, i, fa, one, rfl⟩ := iff.mpr inf
  exact ⟨p, a, i, fa, one, w⟩

theorem price (w : InteriorPrefix x p z) (ih : IH P) (fx : IsFusible x) (xp : x < P) :
    IsFusible z ∧ z < P ∧ hmax x = p + hmax z :=
  CellTrace.price_below ih fx xp w.to_trace

end
end FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.least_of_exact
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.least_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.stop_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.prefix_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.rank_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.stage_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.closed_stage
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_stage
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.pure_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.chart
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.lag_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictCharts.price

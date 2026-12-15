-- `LeafColumnResolves`: ColumnResolves (`LeafStageVisits`) and StageGrid
-- (`LeafStageCount`), both proved outright from one shared lag geometry.
module

public import Fusible.LeafStageMoves
public import Fusible.LeafStageVisits
public import Fusible.LeafStageCount

@[expose] public section

/-!
"For a roof of stage z, lag a and terminal index i, the effective column `C_j = j − a − [i>0]`
resolves z". Both open slots ask this of an arbitrary column `C` obeying the
`StageMoves` rules. The shared geometry is two facts:

* `col_unique`: every such column equals, on `[D', 𝓛]`, the effective
  column `Leaf_stagemoves.col` (`clock j a i − 1`) of the ceiling cores of the rounded V roofs.
  Downward from `C 𝓛 = 𝓛 − p`; at each transition exactly one roof moves
  (`L_columncompare.roof_transition`), and the core of the lowered roof
  (`Leaf_stagemoves.lowered_stop`) fixes the branch. A successor branch for `C` against a limit
  branch for the cores (or back) contradicts `Limit = ¬ IsSucc`.
* `core_resolves`: the stage of a ceiling core is on grid `clock − 1`, since its
  least grid is below the clock (`S3Core.CeilingCore.depth`).

With `succ_height` (a successor on grid `m` has height at most `m`; "C_j ≥ h(z)") this
gives `ColumnResolves` and `StageGrid` with no hypothesis. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le)
open Integration (Fixed Column up)
open L_columncompare (up_bounds roof_transition)
open Leaf_stagecolumns (IsStages)
open Leaf_stagemoves (col col_eq core_at stage_eq lowered_stop clock_pos clock_eq ind)
open S3Core (CeilingCore clock)
noncomputable section

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ}

/-- **The effective column resolves the stage.** -/
theorem core_resolves {P v A : ℚ} {k : ℕ} (c : CeilingCore P v A k) :
    EnxLimit.Grid c.stage (clock k c.p c.i - 1) := by
  obtain ⟨e, he⟩ := least_exists c.lag.1
  have := c.depth e he
  exact gUp he.1 (by omega)

/-- A successor on grid `m` has height at most `m` ("C_j ≥ h(z)"). -/
theorem succ_height {y : ℚ} {m : ℕ} (fy : IsFusible y) (g : EnxLimit.Grid (S y) m) :
    hmax (S y) ≤ m := by
  have h : hmax (S y) = hmax y + 1 := by
    show hmax (y + gapOf y) = _
    unfold gapOf
    exact hmax_succ fy
  rw [h]
  by_contra lt
  have g1 : EnxLimit.Grid (S y - y) (hmax y) :=
    gSub (gUp g (by omega)) (Splits.gridF fy le_rfl)
  have e : S y - y = 1 / 2 ^ (hmax y + 1) := by
    show y + gapOf y - y = _
    unfold gapOf
    ring
  rw [e] at g1
  exact Splits.not_grid_half _ g1

/-- **The column is unique.** Every column obeying the `StageMoves`
rules is the effective column of the ceiling cores on `[D', 𝓛]`. -/
theorem col_unique (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dL : d ≤ L) {z : ℕ → ℚ} {C : ℕ → ℕ}
    (hz : IsStages V d L z) (cL : C L + p = L)
    (hold : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1)
    (move : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
      (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) :
    ∀ j, d ≤ j → j ≤ L → C j = col P v (up V (bit j)) j := by
  suffices h : ∀ r j, d ≤ j → j + r = L → C j = col P v (up V (bit j)) j by
    intro j dj jL
    exact h (L - j) j dj (by omega)
  intro r
  induction r with
  | zero =>
    intro j _ e
    have hj : j = L := by omega
    rw [hj]
    -- `C 𝓛 + p = 𝓛`: the lag of `V − b_H` is `a + [i>0]` for `V = V_𝓛`
    obtain ⟨c⟩ := core_at f u pos g dL le_rfl
    obtain ⟨a, e', lag⟩ := f.lag
    have gA : EnxLimit.Grid (up V (bit L)) L := (up_bounds V L).1
    have Lg : L ≤ H - 1 := by have := u.length; have := f.deep; omega
    have w := lag.2.2
    rw [← Leaf_roofstages.up_of_grid u.gv, show H = H - 1 + 1 by have := f.deep; omega] at w
    obtain ⟨hd, -⟩ := lowered_stop c gA Lg lag.1 w
    have cp := clock_pos c
    have ce := clock_eq c
    rw [col_eq c]
    omega
  | succ r ih =>
    intro j dj e
    have jL : j < L := by omega
    have ih' := ih (j+1) (by omega) (by omega)
    obtain ⟨c⟩ := core_at f u pos g dj jL.le
    obtain ⟨c'⟩ := core_at f u pos g (by omega : d ≤ j+1) jL
    rw [col_eq c]
    rw [col_eq c'] at ih'
    have cp := clock_pos c
    have ce := clock_eq c
    have ce' := clock_eq c'
    rcases roof_transition f u pos g dj jL with ⟨-, same⟩ | ⟨-, mv⟩
    · -- a hold: the same point, one grid finer
      have h1 := hold j dj jL same
      have lag' : StrictLag (up V (bit j)) c'.p c'.stage c'.i := by rw [same]; exact c'.lag
      obtain ⟨e1, -, e2⟩ := lag_unique c.lag lag'
      have hp : c'.p = c.p := by rw [e1]
      have hi : ind c'.i = ind c.i := by rw [e2]
      omega
    · -- a move: the lowered roof's core fixes the branch
      have gA : EnxLimit.Grid (up V (bit j)) j := (up_bounds V j).1
      have w : InteriorPrefix (up V (bit j) - bit (j+1)) c'.p (cellR c'.stage c'.i) := by
        rw [mv, add_sub_cancel_right]; exact c'.lag.2.2
      obtain ⟨hd, y, E, fy, ya, Ee, -, rest⟩ := lowered_stop c gA le_rfl c'.lag.1 w
      have zj := stage_eq hz dj jL.le c
      have zj' := stage_eq hz (by omega : d ≤ j+1) jL c'
      rcases move j dj jL mv with ⟨hS, hC⟩ | ⟨lz, -, hC⟩
      · rcases rest with ⟨-, lz, -, -⟩ | ⟨-, -, hE⟩
        · exact (lz.2.2 ⟨z (j+1), by rw [zj']; exact c'.lag.1, by rw [← zj]; exact hS⟩).elim
        · have i1 : 0 < c'.i := by omega
          have h1 : ind c'.i = 1 := by simp [ind, i1]
          omega
      · rcases rest with ⟨-, -, -, hE⟩ | ⟨-, hS, -⟩
        · have i0 : c'.i = 0 := by omega
          have h0 : ind c'.i = 0 := by simp [ind, i0]
          omega
        · exact (lz.2.2 ⟨y, fy, by rw [zj]; exact hS⟩).elim

/-! ## The two slots -/

/-- **ColumnResolves, proved.** -/
theorem columnResolves_proved : Leaf_stagevisits.ColumnResolves := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z C hz cL hold move j dj jL _
  obtain ⟨c⟩ := core_at f u pos g dj jL.le
  have hC := col_unique f u pos g dL hz cL hold move j dj jL.le
  rw [col_eq c] at hC
  have zj := stage_eq hz dj jL.le c
  have gz : EnxLimit.Grid (z j) (C j) := by rw [hC, zj]; exact core_resolves c
  refine ⟨fun hS => ?_, fun _ => gz⟩
  obtain ⟨c'⟩ := core_at f u pos g (by omega : d ≤ j+1) jL
  have fy : IsFusible (z (j+1)) := by rw [stage_eq hz (by omega) jL c']; exact c'.lag.1
  rw [hS] at gz ⊢
  exact succ_height fy gz

/-- **StageGrid, proved:** the effective column resolves the initial stage. -/
theorem stageGrid_proved : Leaf_stagecount.StageGrid := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z C hz cL hold move
  obtain ⟨c⟩ := core_at f u pos g le_rfl dL
  rw [col_unique f u pos g dL hz cL hold move d le_rfl dL, col_eq c, stage_eq hz le_rfl dL c]
  exact core_resolves c

/-! ## Consumers -/

/-- StageVisits with StageMoves and ColumnResolves discharged; StageBound remains. -/
theorem stageVisits_of (bd : Leaf_stagevisits.StageBound) : Leaf_stagecolumns.StageVisits :=
  Leaf_stagevisits.stageVisits_proved Leaf_stagemoves.stageMoves_proved columnResolves_proved bd

/-- StageCount with StageGrid discharged. -/
theorem stageCount_of (above : Leaf_stagecount.SuccAbove) (split : Leaf_stagecount.LimitSplit)
    (uhold : Leaf_stagecount.UHold) (vis : Leaf_stagecolumns.StageVisits) :
    Leaf_stagecolumns.StageCount :=
  Leaf_stagecount.stageCount_of above split uhold stageGrid_proved vis

/-- The consumer slot `Integration.RoofSteps`: StageMoves, ColumnResolves and StageGrid are
discharged; StageBound, SuccAbove, LimitSplit and UHold remain. -/
theorem roofSteps_of (bd : Leaf_stagevisits.StageBound) (above : Leaf_stagecount.SuccAbove)
    (split : Leaf_stagecount.LimitSplit) (uhold : Leaf_stagecount.UHold) :
    Integration.RoofSteps :=
  Leaf_stagemoves.roofSteps_of (stageVisits_of bd) (stageCount_of above split uhold (stageVisits_of bd))

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.core_resolves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.succ_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.col_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.columnResolves_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.stageGrid_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.stageVisits_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.stageCount_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_columnresolves.roofSteps_of

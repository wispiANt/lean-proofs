-- `LeafStageColumns`: the hypothesis StageColumns of `LeafRoofStages`,
-- split into its fields. The stage field is proved; the Z visit is proved; three named
-- hypotheses remain (StageMoves, StageVisits, StageCount).
module

public import Fusible.LeafRoofStages
public import Fusible.InfiniteRankRounding

@[expose] public section

/-!
`Leaf_roofstages.StageColumns` has five fields. Here:

* **stage, proved.** Every rounded V roof `V_j = up V (bit j)`,
  `D' ≤ j ≤ 𝓛`, has an exact ordered-Ω stage. `roof_lt`: `V_j < v+1` from the roof
  excess `U_j + V_j = c + Y + b_j`, `U_j ≥ X + b_l`, `X ≥ v + 2g(v)` and
  `b_j < width v n` (`j > M`), so `V_j < Y ≤ R < v+1 ≤ P` ("both rounded
  roofs are at most v+1"). Infinite rank survives upward rounding
  ("They are infinite"), and under `IH` an Ω point has a maximal stage.
* **visits, proved for the stage `Z`** (the end of the actual `Y` walk);
  the other stages are the named hypothesis `StageVisits`.
* **columns and moves**: named hypothesis `StageMoves`.
* **count**: named hypothesis `StageCount`.

Each open hypothesis is stated for an arbitrary family `z` of actual exact stages
(`IsStages`); by `Leaf_roofstages.exact_stage_unique` any two agree on `[D', 𝓛]`, so this
is no stronger than the existential form. `StageCount` is stated for every column `C`
obeying the `StageMoves` rules; those rules fix `C` on `[D', 𝓛]` from `C 𝓛 = 𝓛 - p`
backwards, so this too is the single column. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
open Integration (Fixed Column up)
open L_columncompare (up_bounds coarse_lt sum_grid)
open Leaf_roofstages (StageColumns)
noncomputable section

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d j : ℕ}

/-! ## The stage field -/

/-- Every rounded V roof on `[D', 𝓛]` lies below `v+1`. -/
theorem roof_lt (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dj : d ≤ j) (jL : j ≤ L) :
    up V (bit j) < v + 1 := by
  obtain ⟨gUj, Ujlo, Ujhi⟩ := up_bounds (X+bit l) j
  obtain ⟨gVj, Vjlo, Vjhi⟩ := up_bounds V j
  have ex := PullBack.roof_excess jL u.gu u.gv u.sum (sum_grid f u pos g dj)
    gUj Ujlo Ujhi gVj Vjlo Vjhi
  have M := coarse_lt f u pos g
  have w : Integration.width v n = bit (hmax v+1+n) := Integration.width_eq v n
  have bj : bit j < bit (hmax v+1+n) := bit_lt (by omega)
  have bl := bit_pos l
  linarith [f.high, u.upper, f.top]

/-- **Stage field.** Each rounded V roof on `[D', 𝓛]` has an exact
ordered-Ω stage. -/
theorem roof_stage (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dj : d ≤ j) (jL : j ≤ L) :
    ∃ B : OmegaBase, ExactOrderedOmegaDerivative B (up V (bit j)) := by
  obtain ⟨B₀, _, hV⟩ := f.stage
  obtain ⟨gVj, lo, hi⟩ := up_bounds V j
  have inf : InfiniteLeftRank (up V (bit j)) :=
    infinite_rank_round_up_unconditional hV.1.infinite gVj lo hi
  have lt := roof_lt f u pos g dj jL
  have ih : IH (up V (bit j)) := fun w fw wlt => f.ih w fw (by linarith [f.cap])
  obtain ⟨B, hB⟩ := orderedOmegaDerivative_profile_exists ih inf
  refine ⟨B, (hB B).2 le_rfl, fun h => ?_⟩
  have le := (hB _).1 h
  exact (not_le.2 (show B.val < S B.val from lt_add_of_pos_right _ (gapOf_pos _))) le

/-- `z j` is the actual exact stage of the rounded V roof on grid `j`, `D' ≤ j ≤ 𝓛`
(the first field of `StageColumns`). -/
def IsStages (V : ℚ) (d L : ℕ) (z : ℕ → ℚ) : Prop :=
  ∀ j, d ≤ j → j ≤ L → ∃ B : OmegaBase, B.val = z j ∧ ExactOrderedOmegaDerivative B (up V (bit j))

theorem stages_exist (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) : ∃ z : ℕ → ℚ, IsStages V d L z := by
  classical
  refine ⟨fun j => if h : ∃ B : OmegaBase, ExactOrderedOmegaDerivative B (up V (bit j))
    then (Classical.choose h).val else 0, ?_⟩
  intro j dj jL
  have h := roof_stage f u pos g dj jL
  exact ⟨Classical.choose h, by simp only [dif_pos h], Classical.choose_spec h⟩

/-! ## Open fields (named hypotheses, never axioms) -/

/-- **Hypothesis, columns and moves.** For the actual stages
there is an effective column `C` (`C_j = j − a − [i>0]` for lag `a`, terminal index `i`)
 ending at `t₀ = 𝓛 − p`, growing by one at a hold;
at a V move a successor stage drops to its predecessor at unchanged column,
or a limit stage drops to `z − b_{C_j+1}` and the column grows by one.
`LeafStageMoves` proves this in `stageMoves_proved`. -/
def StageMoves : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ z : ℕ → ℚ, IsStages V d L z →
  ∃ C : ℕ → ℕ,
    C L + p = L ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
      (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1))

/-- **Hypothesis, stage visits.** Every actual stage other than `Z` is
visited by the `Y` walk within its `s'` steps. (The stage `Z` is the walk's end:
`visit_Z`, proved.) `LeafStageVisits` proves this from the move, resolution and stage bounds. -/
def StageVisits : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ z : ℕ → ℚ, IsStages V d L z →
  ∀ j, d ≤ j → j ≤ L → z j ≠ Z → ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m

/-- **Hypothesis, the count before the initial stage.** For the actual
stages and the column of `StageMoves`: unless the comparison is in its final
configuration, a stage `z e` with only limit moves before it (`e = D'`;
`e = D'+1`, the landing `A₀ − b_{C₀+1}`) is visited at a step `t ≤ s'` with
`K' ≤ t + C₀`, `K' = h(b')+1+k'`. `LeafStageCount` proves the marking and erasure estimates and combines its hypotheses in `stageCount_of`. -/
def StageCount : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ (z : ℕ → ℚ) (C : ℕ → ℕ), IsStages V d L z →
  C L + p = L →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
    (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) →
  (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z) →
    ∃ e, d ≤ e ∧ e ≤ L ∧ (∀ j, d ≤ j → j < e → ¬ IsSucc (z j)) ∧
      ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z e) m ∧ hmax b+1+k ≤ t + C d)

/-! ## Assembly -/

/-- The stage `Z` is visited: it is the end of the actual `Y` walk, at step `s'`. -/
theorem visit_Z (u : Column X V R Z Y v b n l H p L q k s i) :
    ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR Z m :=
  ⟨s, le_rfl, i, u.walk.at_end⟩

/-- **StageColumns** from its three open fields; the stage field and the
visit of `Z` are proved. -/
theorem stageColumns_proved (mv : StageMoves) (vis : StageVisits) (cnt : StageCount) :
    StageColumns := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl
  obtain ⟨z, hz⟩ := stages_exist f u pos g
  obtain ⟨C, cL, hold, move⟩ := mv f u pos g dl z hz
  refine ⟨z, C, hz, cL, hold, move, ?_, cnt f u pos g dl z C hz cL hold move⟩
  intro j dj jL
  by_cases e : z j = Z
  · rw [e]
    exact visit_Z u
  · exact vis f u pos g dl z hz j dj jL e

/-- The leaf `L_columncompare.RoofStages` from the three open fields. -/
theorem roofStages_of (mv : StageMoves) (vis : StageVisits) (cnt : StageCount) :
    L_columncompare.RoofStages :=
  Leaf_roofstages.roofStages_proved (stageColumns_proved mv vis cnt)

/-- The consumer slot `Integration.RoofSteps` from the three open fields. -/
theorem roofSteps_of (mv : StageMoves) (vis : StageVisits) (cnt : StageCount) :
    Integration.RoofSteps :=
  Leaf_roofstages.roofSteps_of (stageColumns_proved mv vis cnt)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns.roof_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns.roof_stage
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns.stages_exist
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns.visit_Z
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns.stageColumns_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns.roofStages_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagecolumns.roofSteps_of

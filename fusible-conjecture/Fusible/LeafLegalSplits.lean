-- `LeafLegalSplits`: the three Lemma 2.15 floors on the legal splits at Q
-- (StageBound of `LeafStageVisits`; SuccAbove and LimitSplit of
-- `LeafStageCount`), from one floor lemma and one transfer lemma.
module

public import Fusible.LeafStageVisits
public import Fusible.LeafStageCount

@[expose] public section

/-!
Write `c = v + 2g(v) − w` (w = width), `Q = (1 + c + Y)/2`, `U = X + b_l`,
`U_j = up U b_j`, `V_j = up V b_j`, `D' = d`.

Proved here:
* `floors` (ENX Lemma 2.15): on `[D', 𝓛]` both rounded roofs are infinite, their
  one-tick floors `U_j − b_j`, `V_j − b_j` are occupied (`EnxLimit.limit_sub_grid` through
  `StageTransfer.infinite_sub_tick`), and `U_j + V_j = c + Y + b_j`.
* `split_le` (with stage transfer): two arms `x + y = c + Y`,
  each at most `v+1`, form a legal split of `Q`; Q lies in v's window because
  `R₀ < Y < v+1`; stage `a` on `x` and left rank `m` on `y` put `S^m a` at `ref Q v n = Y`
  (`StageTransfer.stage_transfer_window`), whose exact stage is `b'` (`lag_stage`).
  Hence `S^m a ≤ b'`.
* The three slots, each one application of `split_le` to floors:
  - `stage_le` (StageBound): `V_j` with the U floor.
  - `succ_above` (SuccAbove): `V_{D'}` with an infinite U floor; or, for a
    successor `A₀ = S a`, the V floor (stage ≥ a) with the infinite U roof.
  - `limit_split` (LimitSplit): `V_{D'} + δ` with `(U_{D'} − b_{D'}) − δ`,
    `δ = b_{D'+1}`; the second arm is occupied by ENX Lemma 2.15 again, on the U floor at
    grid `D'+1`.

Named hypotheses (each a `def … : Prop`, never an axiom): `SplitWindow`, `VFloorPred`,
`UFloorLimit`, `TranslateArm`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration (Fixed Column up)
open L_columncompare (up_bounds sum_grid coarse_lt)
open Leaf_stagecolumns (IsStages)
noncomputable section

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d j : ℕ}

/-! ## Named hypotheses -/

/-- **Hypothesis ("Q ≤ P₀ < P"; "U = X+w ≤ v+1").** The two facts
the argument has in scope at the split of `Q = (1+c+Y)/2`. `Fixed` and `Column` do not carry
them: `Fixed` bounds `P` only by `v+1 ≤ P` and `X+b_l < P`, and gives no upper bound
`X + b_l ≤ v+1` At both callers of `compare_column` in
`Integration.twice`, `Y ≤ R = ref P v n − tail` gives the second field. -/
def SplitWindow : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i → 0 < q →
  X + bit l ≤ v + 1 ∧ (v+2*gapOf v-Integration.width v n) + Y + 1 ≤ 2*P

/-- **Hypothesis.** "A stage z > 1 leaves an infinite
floor, at least at the predecessor stage for a successor z": for a successor initial stage
`A₀ = S a`, the V floor at `D'` has stage at least `a`. -/
def VFloorPred : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ z : ℕ → ℚ, IsStages V d L z →
  IsSucc (z d) →
  ∃ A : OmegaBase, z d = S A.val ∧ OrderedOmegaDerivative A (up V (bit d) - bit d)

/-- **Hypothesis.** "The U floor is a limit even if finite" (finite floor:
stage 1 of the U roof, `E < D'`, finer-tick rank `≥ 4`). Only the finite case is assumed;
an infinite floor is a limit by `StageTransfer.limit_of_infiniteLeftRank`. Premises are
LimitSplit's. -/
def UFloorLimit : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ (z : ℕ → ℚ) (C : ℕ → ℕ), IsStages V d L z →
  C L + p = L →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
    (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) →
  Limit (z d) → C d < hmax (z d) → (∀ j, S^[j] (z d) ≤ b) →
  ¬ InfiniteLeftRank (up (X+bit l) (bit d) - bit d) →
  ¬ IsSucc (up (X+bit l) (bit d) - bit d)

/-- **Hypothesis, the translate arm.** "The first [arm `V_{D'} + δ`] stays in
its strict charts … and ends on the translate of `A₀+b_{C₀+1}`, occupied by rounding `SA₀`
since `ν(A₀) ≤ C₀ < h₀`. Lift by fusion." Premises are LimitSplit's. -/
def TranslateArm : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ (z : ℕ → ℚ) (C : ℕ → ℕ), IsStages V d L z →
  C L + p = L →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
    (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) →
  Limit (z d) → C d < hmax (z d) → (∀ j, S^[j] (z d) ≤ b) →
  ∃ A : OmegaBase, A.val = z d + bit (C d + 1) ∧
    OrderedOmegaDerivative A (up V (bit d) + bit (d+1))

/-! ## Grid facts -/

/-- `v+1` is on every grid `j ≥ D'` (`M = h(v)+1+n < D'`). -/
theorem grid_v1 (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dj : d ≤ j) : EnxLimit.Grid (v+1) j := by
  have M := coarse_lt f u pos g
  exact gAdd (Splits.gridF f.fv (by omega)) (gOne _)

/-- `R₀ < Y` ("Now R₀ < Y"): `R₀ = v+1−w` is on grid `M < D'`. -/
theorem Y_gt (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) : v + 1 - Integration.width v n < Y := by
  have M := coarse_lt f u pos g
  refine lt_of_le_of_ne u.lower fun e => ?_
  have gv : EnxLimit.Grid v (hmax v+1+n) := Splits.gridF f.fv (by omega)
  have g0 : EnxLimit.Grid (v+1-Integration.width v n) (hmax v+1+n) := by
    rw [Integration.width_eq]
    exact gSub (gAdd gv (gOne _)) (gPow _ _ le_rfl)
  rw [e] at g0
  exact g.2 _ M g0

/-- A grid-`j` point below `v+1` is at most `v+1 − b_j`. -/
theorem le_v1_sub (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dj : d ≤ j) {x : ℚ} (gx : EnxLimit.Grid x j)
    (lt : x < v+1) : x + bit j ≤ v+1 := by
  have := PullBack.bit_le_of_grid_lt gx (grid_v1 f u pos g dj) lt
  linarith

/-- The rounded U roof is at most `v+1` when `U ≤ v+1` ("both rounded roofs are at
most v+1"). -/
theorem U_le (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dj : d ≤ j) (uv : X + bit l ≤ v+1) :
    up (X+bit l) (bit j) ≤ v+1 := by
  obtain ⟨gUj, _, Ujhi⟩ := up_bounds (X+bit l) j
  by_contra h
  push_neg at h
  have := PullBack.bit_le_of_grid_lt (grid_v1 f u pos g dj) gUj h
  linarith

/-! ## The floor lemma (ENX Lemma 2.15) -/

/-- **Floors.** On `[D', 𝓛]` both rounded roofs are infinite, both one-tick
floors are occupied (ENX Lemma 2.15), and the roof excess is exactly `b_j`. -/
theorem floors (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (dj : d ≤ j) (jL : j ≤ L) :
    InfiniteLeftRank (up (X+bit l) (bit j)) ∧ InfiniteLeftRank (up V (bit j)) ∧
    IsFusible (up (X+bit l) (bit j) - bit j) ∧ IsFusible (up V (bit j) - bit j) ∧
    up (X+bit l) (bit j) + up V (bit j) = (v+2*gapOf v-Integration.width v n) + Y + bit j := by
  obtain ⟨gUj, Ujlo, Ujhi⟩ := up_bounds (X+bit l) j
  obtain ⟨gVj, Vjlo, Vjhi⟩ := up_bounds V j
  have iU : InfiniteLeftRank (up (X+bit l) (bit j)) :=
    infinite_rank_round_up_unconditional f.exactU.1 gUj Ujlo Ujhi
  obtain ⟨B₀, _, hV⟩ := f.stage
  have iV : InfiniteLeftRank (up V (bit j)) :=
    infinite_rank_round_up_unconditional hV.1.infinite gVj Vjlo Vjhi
  refine ⟨iU, iV, StageTransfer.infinite_sub_tick iU gUj,
    StageTransfer.infinite_sub_tick iV gVj, ?_⟩
  exact PullBack.roof_excess jL u.gu u.gv u.sum (sum_grid f u pos g dj)
    gUj Ujlo Ujhi gVj Vjlo Vjhi

/-! ## The transfer lemma (legal split at Q) -/

/-- **Split at Q bounds `b'` (stage transfer).**
Arms `x + y = c + Y`, each at most `v+1`, form a legal split of `Q = (1+c+Y)/2`, which lies
in v's window (`R₀ < Y < v+1`) and below `P`. Stage `A` on `x` and left rank `m` on `y`
transfer to `S^m A` at `ref Q v n = Y`, whose exact stage is `b'`. -/
theorem split_le (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d)
    (qp : (v+2*gapOf v-Integration.width v n) + Y + 1 ≤ 2*P)
    {A : OmegaBase} {x y : ℚ} {m : ℕ} (sx : OrderedOmegaDerivative A x) (ry : HasLeftRank m y)
    (sum : x + y = (v+2*gapOf v-Integration.width v n) + Y) (xv : x ≤ v+1) (yv : y ≤ v+1) :
    S^[m] A.val ≤ b := by
  have wd : Integration.width v n = gapOf v / 2^n := rfl
  have gp := gapOf_pos v
  have wle : gapOf v / 2^n ≤ gapOf v := div_le_self gp.le (one_le_pow₀ (by norm_num))
  have e1 : gapOf v / 2^(n+1) = gapOf v / 2^n / 2 := by rw [pow_succ]; ring
  have ylo := Y_gt f u pos g
  have yhi : Y < v+1 := u.upper.trans_lt f.top
  rw [wd] at ylo qp sum
  have lo : Theorem6.edge v n < (1 + (v+2*gapOf v-Integration.width v n) + Y)/2 := by
    unfold Theorem6.edge Theorem6.S; rw [wd]; linarith
  have hi : (1 + (v+2*gapOf v-Integration.width v n) + Y)/2 < Theorem6.edge v (n+1) := by
    unfold Theorem6.edge Theorem6.S; rw [wd, e1]; linarith
  have QP : (1 + (v+2*gapOf v-Integration.width v n) + Y)/2 ≤ P := by rw [wd]; linarith
  have sp : Split ((1 + (v+2*gapOf v-Integration.width v n) + Y)/2) x y := by
    refine ⟨sx.infinite 0, ry.fusible, ?_, ?_⟩
    · rw [abs_lt]; constructor <;> linarith
    · rw [wd]; linarith
  have tr := StageTransfer.stage_transfer_window f.ih f.fv lo hi QP sx ry sp
  have rQ : ref ((1 + (v+2*gapOf v-Integration.width v n) + Y)/2) v n = Y := by
    rw [ref_eq, wd]; ring
  rw [rQ] at tr
  have fb : IsFusible b := u.lag.1
  have b1 : 1 ≤ b := u.lag.2.1
  have exB := (lag_stage u.lag f.ih (u.upper.trans f.below.le) (⟨b, fb, b1⟩ : OmegaBase)).mpr rfl
  rw [← Integration.succ_val]
  by_contra h
  push_neg at h
  apply exB.2
  apply tr.mono
  show S b ≤ (omegaBaseSucc^[m] A).val
  exact Leaf_roofstages.succ_le_of_lt fb (omegaBaseSucc^[m] A).2.1 h

/-! ## The three slots, corrected form (the SplitWindow facts as arguments) -/

/-- **StageBound.** Pair `V_j` (stage `z j`) with the U floor `U_j − b_j`
(occupied, Lemma 2.15): every stage on `[D', 𝓛]` is at most `b'`. -/
theorem stage_le (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d)
    (uv : X + bit l ≤ v + 1) (qp : (v+2*gapOf v-Integration.width v n) + Y + 1 ≤ 2*P)
    {z : ℕ → ℚ} (hz : IsStages V d L z) (dj : d ≤ j) (jL : j ≤ L) : z j ≤ b := by
  obtain ⟨B, eB, hB⟩ := hz j dj jL
  obtain ⟨_, _, fU, _, ex⟩ := floors f u pos g dj jL
  have Vv := Leaf_stagecolumns.roof_lt f u pos g dj jL
  have Uv := U_le f u pos g dj uv
  have := split_le f u pos g qp (m := 0) hB.1 (show HasLeftRank 0 _ from fU)
    (by linarith) Vv.le (by linarith [bit_pos j])
  rw [← eB]
  simpa using this

/-- **SuccAbove.** An infinite U floor at `D'` paired with `V_{D'}`; or, for a
successor `A₀ = S a`, the V floor (stage ≥ a, `VFloorPred`) paired with the infinite U
roof. Either way `b'` is above every finite successor of `A₀`. -/
theorem succ_above (vp : VFloorPred) (f : Fixed P v X V R Z n l H p)
    (u : Column X V R Z Y v b n l H p L q k s i) (pos : 0 < q) (g : LeastGrid Y d) (dL : d ≤ L)
    (uv : X + bit l ≤ v + 1) (qp : (v+2*gapOf v-Integration.width v n) + Y + 1 ≤ 2*P)
    {z : ℕ → ℚ} (hz : IsStages V d L z)
    (h : InfiniteLeftRank (up (X+bit l) (bit d) - bit d) ∨ IsSucc (z d)) :
    ∀ j, S^[j] (z d) ≤ b := by
  obtain ⟨iU, _, _, _, ex⟩ := floors f u pos g le_rfl dL
  have Vv := Leaf_stagecolumns.roof_lt f u pos g le_rfl dL
  have Uv := U_le f u pos g le_rfl uv
  have bd := bit_pos d
  intro j
  rcases h with inf | sc
  · obtain ⟨B, eB, hB⟩ := hz d le_rfl dL
    have := split_le f u pos g qp hB.1 (inf j) (by linarith) Vv.le (by linarith)
    rwa [eB] at this
  · obtain ⟨A, eA, hA⟩ := vp f u pos g dL z hz sc
    have := split_le f u pos g qp hA (iU (j+1)) (by linarith) (by linarith) Uv
    rw [eA, ← Function.iterate_succ_apply]
    exact this

/-- **LimitSplit.** Split `Q` as `(V_{D'} + δ) + ((U_{D'} − b_{D'}) − δ)`,
`δ = b_{D'+1}`. The U floor is a positive limit on grid `D'+1` (infinite, or `UFloorLimit`),
so ENX Lemma 2.15 occupies the second arm; the first has stage `A₀ + b_{C₀+1}`
(`TranslateArm`). Both arms are at most `v+1` and the split gives `b' ≥ A₀ + b_{C₀+1}`. -/
theorem limit_split (ul : UFloorLimit) (ta : TranslateArm) (f : Fixed P v X V R Z n l H p)
    (u : Column X V R Z Y v b n l H p L q k s i) (pos : 0 < q) (g : LeastGrid Y d) (dL : d ≤ L)
    (uv : X + bit l ≤ v + 1) (qp : (v+2*gapOf v-Integration.width v n) + Y + 1 ≤ 2*P)
    (z : ℕ → ℚ) (C : ℕ → ℕ) (hz : IsStages V d L z) (cL : C L + p = L)
    (hold : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1)
    (move : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
      (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1))
    (lim : Limit (z d)) (ch : C d < hmax (z d)) (above : ∀ j, S^[j] (z d) ≤ b) :
    z d + bit (C d + 1) ≤ b := by
  obtain ⟨_, _, fW, _, ex⟩ := floors f u pos g le_rfl dL
  obtain ⟨gUd, Udlo, _⟩ := up_bounds (X+bit l) d
  obtain ⟨gVd, _, _⟩ := up_bounds V d
  have Vv := Leaf_stagecolumns.roof_lt f u pos g le_rfl dL
  have Uv := U_le f u pos g le_rfl uv
  -- the U floor is a positive limit on grid D'+1
  have nsW : ¬ IsSucc (up (X+bit l) (bit d) - bit d) := by
    by_cases inf : InfiniteLeftRank (up (X+bit l) (bit d) - bit d)
    · exact (StageTransfer.limit_of_infiniteLeftRank inf).2.2
    · exact ul f u pos g dL z C hz cL hold move lim ch above inf
  have bd1 : bit d ≤ 1 := by
    show (1:ℚ) / 2^d ≤ 1
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have W₀ : 0 < up (X+bit l) (bit d) - bit d := by
    linarith [f.high, f.band, gapOf_pos v, bit_pos l]
  have gW : EnxLimit.Grid (up (X+bit l) (bit d) - bit d) (d+1) :=
    gUp (gSub gUd (gPow _ _ le_rfl)) (by omega)
  have f2 : IsFusible (up (X+bit l) (bit d) - bit d - bit (d+1)) :=
    limit_sub_grid fW W₀ nsW gW
  -- the first arm
  obtain ⟨A, eA, hA⟩ := ta f u pos g dL z C hz cL hold move lim ch above
  have step := le_v1_sub f u pos g le_rfl gVd Vv
  have bs : bit (d+1) ≤ bit d := bit_le (by omega)
  have bs0 := bit_pos (d+1)
  have := split_le f u pos g qp (m := 0) hA (show HasLeftRank 0 _ from f2)
    (by linarith) (by linarith) (by linarith)
  rw [← eA]
  simpa using this

/-! ## The slots -/

/-- `Leaf_stagevisits.StageBound`. -/
theorem stageBound_proved (w : SplitWindow) : Leaf_stagevisits.StageBound := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g _ z hz j dj jL
  obtain ⟨uv, qp⟩ := w f u pos
  exact stage_le f u pos g uv qp hz dj jL

/-- `Leaf_stagecount.SuccAbove`. -/
theorem succAbove_proved (w : SplitWindow) (vp : VFloorPred) : Leaf_stagecount.SuccAbove := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z hz h
  obtain ⟨uv, qp⟩ := w f u pos
  exact succ_above vp f u pos g dL uv qp hz h

/-- `Leaf_stagecount.LimitSplit`. -/
theorem limitSplit_proved (w : SplitWindow) (ul : UFloorLimit) (ta : TranslateArm) :
    Leaf_stagecount.LimitSplit := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z C hz cL hold move lim ch above
  obtain ⟨uv, qp⟩ := w f u pos
  exact limit_split ul ta f u pos g dL uv qp z C hz cL hold move lim ch above

/-- The consumer `Leaf_stagecolumns.StageCount` with SuccAbove and LimitSplit discharged. -/
theorem stageCount_of (w : SplitWindow) (vp : VFloorPred) (ul : UFloorLimit)
    (ta : TranslateArm) (uhold : Leaf_stagecount.UHold) (grid : Leaf_stagecount.StageGrid)
    (vis : Leaf_stagecolumns.StageVisits) : Leaf_stagecolumns.StageCount :=
  Leaf_stagecount.stageCount_of (succAbove_proved w vp) (limitSplit_proved w ul ta) uhold grid vis

/-- The consumer slot `Integration.RoofSteps` with all three legal splits discharged. -/
theorem roofSteps_of (w : SplitWindow) (vp : VFloorPred) (ul : UFloorLimit)
    (ta : TranslateArm) (uhold : Leaf_stagecount.UHold) (grid : Leaf_stagecount.StageGrid)
    (mv : Leaf_stagecolumns.StageMoves) (rs : Leaf_stagevisits.ColumnResolves) :
    Integration.RoofSteps :=
  Leaf_stagevisits.roofSteps_of mv rs (stageBound_proved w)
    (stageCount_of w vp ul ta uhold grid
      (Leaf_stagevisits.stageVisits_proved mv rs (stageBound_proved w)))

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.floors
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.split_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.stage_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.succ_above
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.limit_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.stageBound_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.succAbove_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.limitSplit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.stageCount_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legalsplits.roofSteps_of

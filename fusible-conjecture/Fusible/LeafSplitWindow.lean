-- `LeafSplitWindow`: the SplitWindow facts of `LeafLegalSplits`, derived at the
-- caller of the comparison and carried to the three legal splits.
module

public import Fusible.LeafLegalSplits
public import Fusible.LeafDatum

@[expose] public section

/-!
`Leaf_legalsplits.SplitWindow` asks, for every `Fixed`/`Column` with `q' > 0`, for
`U = X + b_l ≤ v+1` and `c + Y + 1 ≤ 2P` (`c = v + 2g(v) − d`, `d = width`). `Fixed` and
`Column` cannot give them: neither has the sum `X + V = c + R` or a lower bound on `V`.
The argument gets both from the original row:
* "Both pairs have lower bound L and upper bound R−d" and `X + V = c + R = 2P₀ − 1`, so
  `X ≤ R − d`; in carry `w ≤ d` ("The strict range forces original carry too, so
  w ≤ d, U = X+w ≤ v+1"); in edge and bottom `R = R₀`, which `Y > R₀` excludes.
* `c + R + 1 = 2P₀ = 2P − θ ≤ 2P` (`P₀ = P − θ/2`), and `Y ≤ R`, which is
  "Q = (1+c+Y)/2 ≤ P₀ < P".

`RowWindow` is that row fact. `rowWindow_of` proves it from `Integration.Local` (the caller's
`local_data`: width row cases, sum, `L ≤ V − b_H`) and `R = ref − tail`. `split_window` turns it
into the two SplitWindow facts at any column of that row. The corrected slot `RoofStepsW` is
`Integration.RoofSteps` with the premise `RowWindow P v X R n l`; `roofStepsW_of` proves it
from the `LeafLegalSplits` lemmas `stage_le`, `succ_above`, `limit_split` (which take the facts as
arguments) with no SplitWindow. `compare_columnW` and `twiceW` pass the row fact through the comparisons. `finite_caseTW`
derives it from `localR`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
noncomputable section

/-! ## The row fact -/

/-- **The row window.** For the comparison row `R`: either `R`
is the lower window end `R₀ = v+1−d` (edge and bottom), or `U = X + b_l ≤ v+1` (carry); and
`c + R + 1 ≤ 2P`, i.e. `P₀ ≤ P`. -/
def RowWindow (P v X R : ℚ) (n l : ℕ) : Prop :=
  (R = v+1-Integration.width v n ∨ X + bit l ≤ v+1) ∧
  (v+2*gapOf v-Integration.width v n) + R + 1 ≤ 2*P

section Row
variable {C n D l H : ℕ} {P v F g X V R : ℚ}

/-- **The row window holds at the comparison row.** From the
caller's `Local` data at `R = ref − tail`: in carry (`M < D ≤ l`) `b_l ≤ d` and
`X = c + R − V ≤ R − d − b_H`, so `X + b_l < R < v+1`; in edge and bottom `R = R₀`. And
`c + R + 1 = 2P − tail ≤ 2P` by `ref = 2P − 1 − c`. -/
theorem rowWindow_of (loc : Integration.Local P v X V R n D l H)
    (eq : R = ref P v n - Integration.tail P v g n) : RowWindow P v X R n l := by
  have t := (Integration.tail_bounds P v g n).1
  have hs := loc.sum
  have hF := loc.highF
  have rq := ref_eq P v n
  have wd : Integration.width v n = gapOf v / 2^n := rfl
  refine ⟨?_, by linarith⟩
  have w := loc.widthOK
  dsimp only [Integration.LocalWidth] at w
  obtain ⟨_, flt, _, cases⟩ := w
  rcases cases with ⟨_, Mlt, _, _⟩ | ⟨e0, _, _⟩ | ⟨e0, _, _⟩
  · right
    have bl : bit l ≤ Integration.width v n := by
      rw [Integration.width_eq]
      exact bit_le (by have := loc.start; omega)
    have bH := bit_pos H
    linarith
  · left; linarith
  · left; linarith

end Row

section Window
variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ}

/-- **SplitWindow at a column of the row.** `Y > R₀` (proved,
`Leaf_legalsplits.Y_gt`) and `Y ≤ R` exclude `R = R₀`, leaving the carry bound `U ≤ v+1`;
`Y ≤ R` gives `c + Y + 1 ≤ 2P`. -/
theorem split_window (f : Integration.Fixed P v X V R Z n l H p)
    (u : Integration.Column X V R Z Y v b n l H p L q k s i) (pos : 0 < q) (g : LeastGrid Y d)
    (w : RowWindow P v X R n l) :
    X + bit l ≤ v + 1 ∧ (v+2*gapOf v-Integration.width v n) + Y + 1 ≤ 2*P := by
  refine ⟨?_, by linarith [u.upper, w.2]⟩
  rcases w.1 with e | h
  · have := Leaf_legalsplits.Y_gt f u pos g
    linarith [u.upper]
  · exact h

end Window

/-! ## The corrected slots (the originals with the premise `RowWindow P v X R n l`) -/

section Chain
open Integration (Fixed Column up)
open Leaf_stagecolumns (IsStages StageMoves visit_Z)
open Leaf_stagecount (count_above succ_grid on_run count_erasure)
-- `Leaves9`: trace_prefix from its owner WalkApi (LeafStageCount de-duplicated).
open Leaf_walkapi (trace_prefix)
open L_columncompare (moveAt moveList)
open PullBack (RoofMove colAfter)

def StageVisitsW : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → RowWindow P v X R n l → ∀ z : ℕ → ℚ, IsStages V d L z →
  ∀ j, d ≤ j → j ≤ L → z j ≠ Z → ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m
def StageCountW : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → RowWindow P v X R n l → ∀ (z : ℕ → ℚ) (C : ℕ → ℕ), IsStages V d L z →
  C L + p = L →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
    (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) →
  (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z) →
    ∃ e, d ≤ e ∧ e ≤ L ∧ (∀ j, d ≤ j → j < e → ¬ IsSucc (z j)) ∧
      ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z e) m ∧ hmax b+1+k ≤ t + C d)
def StageColumnsW : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → RowWindow P v X R n l →
  ∃ (z : ℕ → ℚ) (C : ℕ → ℕ),
    (∀ j, d ≤ j → j ≤ L →
      ∃ B : OmegaBase, B.val = z j ∧ ExactOrderedOmegaDerivative B (up V (bit j))) ∧
    C L + p = L ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
      (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) ∧
    (∀ j, d ≤ j → j ≤ L → ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m) ∧
    (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z) →
      ∃ e, d ≤ e ∧ e ≤ L ∧ (∀ j, d ≤ j → j < e → ¬ IsSucc (z j)) ∧
        ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z e) m ∧ hmax b+1+k ≤ t + C d)

def RoofStagesW : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → RowWindow P v X R n l →
  ∃ (C : ℕ → ℕ) (succ : ℕ → Bool) (st : ℕ → ℚ) (t₀ : ℕ),
    C L + p = L ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      C (j+1) = if succ j then C j else C j + 1) ∧
    t₀ ≤ s ∧
    (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) → succ j →
      IsFusible (st j) ∧ ∃ t, t₀ < t ∧ t ≤ s ∧ ∃ m, T^[t] (cellR b k) = cellR (st j) m) ∧
    (∀ j j', d ≤ j → j < j' → j' < L →
      up V (bit j) = up V (bit (j+1)) + bit (j+1) → succ j →
      up V (bit j') = up V (bit (j'+1)) + bit (j'+1) → succ j' → st j' < st j) ∧
    (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z) → hmax b+1+k ≤ t₀ + C d)

def RoofStepsW : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → RowWindow P v X R n l →
  ∃ (ms : List PullBack.RoofMove) (c : ℕ),
    d+ms.length = L ∧ PullBack.colAfter c ms + p = L ∧
    (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z) →
      hmax b+1+k+ms.count .succMove ≤ s+c)
/-- `Integration.RoofSteps` is stronger than the corrected slot. -/
theorem roofStepsW_of_roofSteps (h : Integration.RoofSteps) : RoofStepsW :=
  fun f u pos g dl _ => h f u pos g dl

/-! ## The chain, with the legal splits taking the facts from `split_window` -/

/-- **StageVisits** with StageBound replaced by `Leaf_legalsplits.stage_le`. -/
theorem stageVisitsW_proved (mv : StageMoves) (rs : Leaf_stagevisits.ColumnResolves) :
    StageVisitsW := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl wr z hz j dj jL _
  obtain ⟨uv, qp⟩ := split_window f u pos g wr
  obtain ⟨C, cL, hold, move⟩ := mv f u pos g dl z hz
  obtain ⟨t, ts, m, vt, _⟩ := Leaf_stagevisits.visits_prec f u pos g z C hz cL hold move
    (rs f u pos g dl z C hz cL hold move)
    (fun j dj jL => Leaf_legalsplits.stage_le f u pos g uv qp hz dj jL) j dj jL
  exact ⟨t, ts, m, vt⟩

/-! **StageCount**: `Leaf_stagecount.stageCount_of` with SuccAbove and
LimitSplit replaced by `Leaf_legalsplits.succ_above` and `Leaf_legalsplits.limit_split`. -/
theorem stageCountW_of (vp : Leaf_legalsplits.VFloorPred) (ul : Leaf_legalsplits.UFloorLimit)
    (ta : Leaf_legalsplits.TranslateArm) (uhold : Leaf_stagecount.UHold)
    (grid : Leaf_stagecount.StageGrid) (vis : StageVisitsW) : StageCountW := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL wr z C hz cL hold move fin
  obtain ⟨uv, qp⟩ := split_window f u pos g wr
  have fb : IsFusible b := u.lag.1
  -- the stages are occupied and at least 1
  have occ : ∀ j, d ≤ j → j ≤ L → IsFusible (z j) ∧ 1 ≤ z j := fun j h1 h2 => by
    obtain ⟨B, hB, -⟩ := hz j h1 h2
    exact hB ▸ B.2
  -- every stage is visited within s' steps
  have visit : ∀ j, d ≤ j → j ≤ L → ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m := by
    intro j h1 h2
    by_cases e : z j = Z
    · rw [e]; exact visit_Z u
    · exact vis f u pos g dL wr z hz j h1 h2 e
  obtain ⟨fA, A1⟩ := occ d le_rfl dL
  have gA := grid f u pos g dL z C hz cL hold move
  -- b' ≥ A₀: the walk does not rise
  have Ab : z d ≤ b := by
    obtain ⟨t, ts, m, vt⟩ := visit d le_rfl dL
    have tr := ((trace_prefix u.walk t ts).lower (by norm_num : (1:ℚ) ≤ 2))
    have le := PullBack.trace_le tr
    rw [vt] at le
    exact ReferenceBit.cell_base_le fb fA
      (by linarith [(ReferenceBit.cell_bounds (z d) m).1])
  by_cases succ : ∀ j, S^[j] (z d) ≤ b
  · -- count the marks before A₀
    obtain ⟨t, ts, m, vt⟩ := visit d le_rfl dL
    refine ⟨d, le_rfl, dL, fun j h1 h2 => absurd h2 (by omega), t, ts, m, vt, ?_⟩
    refine count_above fb fA succ (fun lt _ => ⟨gA, ?_⟩) vt
    have ns : ¬ IsSucc (z d) := by
      rintro ⟨p0, fp0, e⟩
      rw [e] at gA lt
      have := succ_grid fp0 gA
      have hh : hmax (p0 + gapOf p0) = hmax p0 + 1 := hmax_succ fp0
      omega
    exact Leaf_legalsplits.limit_split ul ta f u pos g dL uv qp z C hz cL hold move ⟨fA, by linarith, ns⟩ lt succ
  · -- b' on the finite successor run of a limit A₀ with finite U floor
    obtain ⟨jr, hb⟩ := on_run fA fb Ab succ
    have nab : ¬ (InfiniteLeftRank (up (X+bit l) (bit d) - bit d) ∨ IsSucc (z d)) :=
      fun h => succ (Leaf_legalsplits.succ_above vp f u pos g dL uv qp hz h)
    push Not at nab
    obtain ⟨nInf, ns⟩ := nab
    have lim : Limit (z d) := ⟨fA, by linarith, ns⟩
    rcases dL.lt_or_eq with dlt | deq
    swap
    · -- no transition: 𝓛 = D', A₀ = Z, the final configuration
      exfalso
      subst deq
      have zZ := Leaf_stagecount.stage_top f u hz le_rfl
      rw [zZ] at lim hb
      rcases fin with h | h
      · omega
      · exact h ⟨lim, jr, hb⟩
    have vm := Leaf_stagecount.v_moves f u pos g dlt (uhold f u pos g dlt z hz nInf lim)
    rcases move d le_rfl dlt vm with ⟨e, -⟩ | ⟨-, e, -⟩
    · exact absurd ⟨z (d+1), (occ (d+1) (by omega) dlt).1, e⟩ ns
    obtain ⟨t, ts, m, vt⟩ := visit (d+1) (by omega) dlt
    refine ⟨d+1, by omega, dlt, fun j h1 h2 => ?_, t, ts, m, vt, ?_⟩
    · rw [show j = d by omega]; exact ns
    rw [e] at vt
    subst hb
    exact count_erasure fA (by linarith) ns (gUp gA (by omega)) vt

/-! `Leaf_stagecolumns.stageColumns_proved` on the corrected slots. -/
theorem stageColumnsW_proved (mv : StageMoves) (vis : StageVisitsW) (cnt : StageCountW) :
    StageColumnsW := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl wr
  obtain ⟨z, hz⟩ := Leaf_stagecolumns.stages_exist f u pos g
  obtain ⟨C, cL, hold, move⟩ := mv f u pos g dl z hz
  refine ⟨z, C, hz, cL, hold, move, ?_, cnt f u pos g dl wr z C hz cL hold move⟩
  intro j dj jL
  by_cases e : z j = Z
  · rw [e]
    exact visit_Z u
  · exact vis f u pos g dl wr z hz j dj jL e


/-! `Leaf_roofstages.roofStages_proved` on the corrected slots. -/
open Classical in
/-- **RoofStages** from the stage columns. -/
theorem roofStagesW_proved (h : StageColumnsW) : RoofStagesW := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl wr
  obtain ⟨z, C, stage, cL, hold, move, visit, count⟩ := h f u pos g dl wr
  have fz : ∀ j, d ≤ j → j ≤ L → IsFusible (z j) := by
    intro j dj jL
    obtain ⟨B, e, _⟩ := stage j dj jL
    exact e ▸ B.2.1
  -- a hold keeps the exact stage
  have keep : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → z (j+1) = z j := by
    intro j dj jL same
    obtain ⟨B, eB, hB⟩ := stage j dj jL.le
    obtain ⟨B', eB', hB'⟩ := stage (j+1) (by omega) jL
    rw [same] at hB
    rw [← eB, ← eB']
    exact Leaf_roofstages.exact_stage_unique hB' hB
  -- a V move strictly lowers the stage
  have drop : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      z (j+1) < z j := by
    intro j dj jL mv
    rcases move j dj jL mv with ⟨e, _⟩ | ⟨_, e, _⟩
    · rw [e]
      exact lt_add_of_pos_right _ (gapOf_pos _)
    · rw [e]
      exact sub_lt_self _ (bit_pos _)
  have step : ∀ j, d ≤ j → j < L → z (j+1) ≤ z j := by
    intro j dj jL
    by_cases same : up V (bit j) = up V (bit (j+1))
    · exact (keep j dj jL same).le
    · exact (drop j dj jL (L_columncompare.v_moves f u pos g dj (by omega) same)).le
  have anti : ∀ j r, d ≤ j → j + r ≤ L → z (j + r) ≤ z j := by
    intro j r dj jr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc]
      exact (step (j+r) (by omega) (by omega)).trans (ih (by omega))
  have antiLe : ∀ j j', d ≤ j → j ≤ j' → j' ≤ L → z j' ≤ z j := by
    intro j j' dj jj j'L
    have := anti j (j'-j) dj (by omega)
    rwa [Nat.add_sub_of_le jj] at this
  -- the kind of each V move is forced by its stage
  have kindS : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      IsSucc (z j) → C (j+1) = C j := by
    intro j dj jL mv sc
    rcases move j dj jL mv with ⟨_, e⟩ | ⟨lim, _, _⟩
    · exact e
    · exact (lim.2.2 sc).elim
  have kindL : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      ¬ IsSucc (z j) → C (j+1) = C j + 1 := by
    intro j dj jL mv ns
    rcases move j dj jL mv with ⟨e, _⟩ | ⟨_, _, e⟩
    · exact (ns ⟨z (j+1), fz (j+1) (by omega) jL, e⟩).elim
    · exact e
  -- the step t₀: the count's visit, or the visit of the initial stage
  obtain ⟨e, de, eL, lims, t₀, t0s, m₀, v₀, cnt⟩ : ∃ e, d ≤ e ∧ e ≤ L ∧
      (∀ j, d ≤ j → j < e → ¬ IsSucc (z j)) ∧ ∃ t₀ ≤ s, ∃ m₀,
        T^[t₀] (cellR b k) = cellR (z e) m₀ ∧
        ((d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z)) → hmax b+1+k ≤ t₀ + C d) := by
    by_cases cond : d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z)
    · obtain ⟨e, de, eL, lims, t₀, t0s, m₀, v₀, cnt⟩ := count cond
      exact ⟨e, de, eL, lims, t₀, t0s, m₀, v₀, fun _ => cnt⟩
    · obtain ⟨t₀, t0s, m₀, v₀⟩ := visit d le_rfl dl
      exact ⟨d, le_rfl, dl, fun j a c => absurd c (by omega), t₀, t0s, m₀, v₀, fun c => (cond c).elim⟩
  refine ⟨C, fun j => decide (IsSucc (z j)), fun j => z (j+1), t₀, cL, hold, ?_, t0s, ?_, ?_, cnt⟩
  · intro j dj jL mv
    by_cases sc : IsSucc (z j)
    · beta_reduce
      rw [if_pos (decide_eq_true sc)]
      exact kindS j dj jL mv sc
    · beta_reduce
      rw [if_neg (fun h => sc (of_decide_eq_true h))]
      exact kindL j dj jL mv sc
  · intro j dj jL mv sc
    have sc' : IsSucc (z j) := of_decide_eq_true sc
    have ej : e ≤ j := by
      by_contra! lt
      exact lims j dj lt sc'
    refine ⟨fz (j+1) (by omega) jL, ?_⟩
    obtain ⟨t, ts, m, vt⟩ := visit (j+1) (by omega) jL
    refine ⟨t, ?_, ts, m, vt⟩
    have lt : z (j+1) < z e := (drop j dj jL mv).trans_le (antiLe e j de ej jL.le)
    exact Leaf_roofstages.visit_order (by norm_num) u.walk (fz (j+1) (by omega) jL) (fz e de eL) lt ts t0s vt v₀
  · intro j j' dj jj j'L mv sc mv' sc'
    exact (drop j' (by omega) j'L mv').trans_le (antiLe (j+1) j' (by omega) jj j'L.le)

/-! `L_columncompare.roofSteps_proved` on the corrected slots. -/
theorem roofStepsW_proved (h : RoofStagesW) : RoofStepsW := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl wr
  obtain ⟨C, succ, st, t₀, cL, hold, move, t0s, vis, anti, before⟩ := h f u pos g dl wr
  have step : ∀ j, d ≤ j → j < L →
      C (j+1) = if moveAt V succ j = .succMove then C j else C j + 1 := by
    intro j dj jL
    unfold moveAt
    by_cases same : up V (bit j) = up V (bit (j+1))
    · rw [if_pos same, hold j dj jL same]
      rfl
    · rw [if_neg same, move j dj jL (L_columncompare.v_moves f u pos g dj jL same)]
      cases succ j <;> rfl
  let ms := moveList V succ d (L-d)
  have len : d + ms.length = L := by
    simp only [ms, moveList, List.length_map, List.length_range']
    omega
  have last : colAfter (C d) ms + p = L := by
    rw [L_columncompare.colAfter_moveList step (L-d) d le_rfl (by omega), show d + (L-d) = L by omega]
    exact cL
  -- the successor moves reach distinct targets after step t₀
  let l' := (List.range' d (L-d)).filter (fun j => moveAt V succ j == .succMove)
  have mem : ∀ j ∈ l', d ≤ j ∧ j < L ∧
      up V (bit j) = up V (bit (j+1)) + bit (j+1) ∧ succ j = true := by
    intro j hj
    rw [List.mem_filter, List.mem_range'_1, beq_iff_eq] at hj
    obtain ⟨⟨dj, jL⟩, sm⟩ := hj
    have jL' : j < L := by omega
    unfold moveAt at sm
    by_cases same : up V (bit j) = up V (bit (j+1))
    · rw [if_pos same] at sm; cases sm
    · rw [if_neg same] at sm
      refine ⟨dj, jL', L_columncompare.v_moves f u pos g dj jL' same, ?_⟩
      cases e : succ j
      · rw [e] at sm; cases sm
      · rfl
  have cnt : l'.toFinset.card ≤ (Finset.Ioc t₀ s).card := by
    have hv : ∀ x : l'.toFinset, ∃ t ∈ Finset.Ioc t₀ s, ∃ m,
        T^[t] (cellR b k) = cellR (st x.1) m := by
      intro x
      obtain ⟨dj, jL, mv, sc⟩ := mem x.1 (List.mem_toFinset.1 x.2)
      obtain ⟨_, t, lo, hi, m, e⟩ := vis x.1 dj jL mv sc
      exact ⟨t, Finset.mem_Ioc.2 ⟨lo, hi⟩, m, e⟩
    have inj : Function.Injective (fun x : l'.toFinset => st x.1) := by
      intro x y e
      obtain ⟨dx, xL, mx, sx⟩ := mem x.1 (List.mem_toFinset.1 x.2)
      obtain ⟨dy, yL, my, sy⟩ := mem y.1 (List.mem_toFinset.1 y.2)
      apply Subtype.ext
      rcases lt_trichotomy x.1 y.1 with lt | eq | gt
      · exact ((anti _ _ dx lt yL mx sx my sy).ne e.symm).elim
      · exact eq
      · exact ((anti _ _ dy gt xL my sy mx sx).ne e).elim
    have fus : ∀ x : l'.toFinset, IsFusible (st x.1) := by
      intro x
      obtain ⟨dj, jL, mv, sc⟩ := mem x.1 (List.mem_toFinset.1 x.2)
      exact (vis x.1 dj jL mv sc).1
    have c := L_columncompare.visits_le (x := cellR b k) (Finset.Ioc t₀ s) _ inj fus hv
    rwa [Fintype.card_coe] at c
  have nodup : l'.Nodup := List.Nodup.filter _ List.nodup_range'
  have count : ms.count .succMove ≤ s - t₀ := by
    have e1 : ms.count .succMove = l'.length := L_columncompare.count_moveList V succ d (L-d)
    rw [e1, ← List.toFinset_card_of_nodup nodup]
    rwa [Nat.card_Ioc] at cnt
  refine ⟨ms, C d, len, last, fun cond => ?_⟩
  have b0 := before cond
  omega


/-- **RoofSteps, corrected slot**, with the three legal splits proved and no
SplitWindow: the remaining binders are `LeafLegalSplits`'s VFloorPred, UFloorLimit, TranslateArm and
the stage leaves' UHold, StageGrid, StageMoves, ColumnResolves. -/
theorem roofStepsW_of (vp : Leaf_legalsplits.VFloorPred) (ul : Leaf_legalsplits.UFloorLimit)
    (ta : Leaf_legalsplits.TranslateArm) (uhold : Leaf_stagecount.UHold)
    (grid : Leaf_stagecount.StageGrid) (mv : StageMoves)
    (rs : Leaf_stagevisits.ColumnResolves) : RoofStepsW :=
  roofStepsW_proved (roofStagesW_proved (stageColumnsW_proved mv (stageVisitsW_proved mv rs)
    (stageCountW_of vp ul ta uhold grid (stageVisitsW_proved mv rs))))

end Chain

/-! ## The consumers, with the row fact passed through -/

section Consumers
open Integration
variable {C n D l K H : ℕ} {P v F g X V θ r : ℚ}

/-! `Integration.compare_column` on the corrected slot. -/
theorem compare_columnW (pureMatch : PureMatch) (steps : RoofStepsW)
    {R Z Y b : ℚ} {p L q k s i : ℕ} (f : Fixed P v X V R Z n l H p)
    (u : Column X V R Z Y v b n l H p L q k s i) (wr : RowWindow P v X R n l) :
    0 < q ∧ LeastGrid Y L ∧ Limit Z ∧ ∃ j, b = S^[j] Z := by
  have h23 := PullBack.count_23 u.prec u.time
  have pos : 0 < q := Nat.pos_of_ne_zero fun zero =>
    PullBack.pure_start_excluded h23 zero (pureMatch f u zero)
  obtain ⟨d,g⟩ := least_exists (u.inf 0)
  have bound : d ≤ q+(hmax b+1+k) := by
    obtain ⟨le,grid⟩ := u.lag.2.2.grid g
    have : d-q ≤ hmax b+1+k := le_of_not_gt fun lt =>
      grid.2 _ lt (ReferenceBit.cell_grid u.lag.1 k)
    omega
  have dl : d ≤ L := by
    let M := hmax v+1+n
    have gv : EnxLimit.Grid v M := Splits.gridF f.fv (by unfold M; omega)
    have gm : EnxLimit.Grid (2*gapOf v) M := by
      rw [two_gapOf]; exact gUp (grid_bit _) (by unfold M; omega)
    have gw : EnxLimit.Grid (Integration.width v n) M := by rw [Integration.width_eq]; exact grid_bit _
    have c := gSub (gAdd gv gm) gw
    have eq : Y = X+bit l+V-(v+2*gapOf v-Integration.width v n)-bit L := by linarith [u.sum]
    rcases le_or_gt M L with ml | ml
    · apply le_of_not_gt
      intro lt
      apply g.2 L lt
      rw [eq]
      exact gSub (gSub (gAdd u.gu u.gv) (gUp c ml)) (grid_bit _)
    have gy : EnxLimit.Grid Y M := by
      rw [eq]
      exact gSub (gSub (gUp (gAdd u.gu u.gv) ml.le) c) (gUp (grid_bit _) ml.le)
    have top : Y < v+1 := u.upper.trans_lt f.top
    have step : Y+bit M ≤ v+1 := gStep gy (gAdd gv (gOne _)) top
    have wb : Integration.width v n = bit (hmax v+n+1) := by rw [Integration.width_eq,show hmax v+1+n = hmax v+n+1 by omega]
    have bot : Y = v+1-bit (hmax v+n+1) := by
      change Y+bit (hmax v+1+n) ≤ v+1 at step
      rw [← Integration.width_eq] at step
      linarith [u.lower]
    have occ : IsFusible (base Y) := (base_spec (by linarith [infinite_left_rank_ge_two u.inf] : 1 ≤ Y)).1
    have head : Y = cellR (base Y) (idx Y) := by
      rw [bot]; exact (StageTransfer.bottom_reference_pure f.fv (by linarith [f.band]) n).1
    have one : 1 ≤ base Y := by
      rw [bot]; exact le_trans (by norm_num) (StageTransfer.bottom_reference_base_ge_two f.fv f.band n)
    have start : StrictLag Y 0 (base Y) (idx Y) :=
      ⟨occ,one,by rw [← head]; exact .nil _⟩
    exact (pos.ne' (lag_unique u.lag start).1).elim
  obtain ⟨ms,c,len,last,cost⟩ := steps f u pos g dl wr
  have h24 := (PullBack.count_24 ms len last bound h23).2.2
  have good : ¬ (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z)) :=
    fun bad => PullBack.comparison_count_contradiction h24 (cost bad)
  have eq := le_antisymm dl (le_of_not_gt fun bad => good (.inl bad))
  exact ⟨pos,eq ▸ g,Classical.byContradiction fun bad => good (.inr bad)⟩

/-! `Integration.twice` on the corrected slot; both comparisons (at `R` and at the shifted `Y`)
are on the row `R`, so one row fact serves both. -/
set_option maxHeartbeats 1000000 in
theorem twiceW (pureMatch : PureMatch) (steps : RoofStepsW) (rigid : Rigid)
    (equalLift : EqualLiftN) (shift : Shift) (newTrace : NewTrace)
    (z : Normal C P v F g n D l X V) {R Z b : ℚ} {p q k s i : ℕ}
    (eq : R = ref P v n - Integration.tail P v g n)
    (f : Fixed P v X V R Z n l (hmax g) p)
    (u : Column X V R Z R v b n l (hmax g) p l q k s i) (wr : RowWindow P v X R n l) :
    False := by
  obtain ⟨pos,gr,lim,run⟩ := compare_columnW pureMatch steps f u wr
  obtain ⟨same,clock,bs,depth,kp,prec,top⟩ := rigid z eq f u pos gr lim run
  obtain ⟨E,gu⟩ := least_exists (z.exactU.1 0)
  obtain ⟨e,gv⟩ := least_exists (z.infiniteV 0)
  have el : E < l := by
    have le := le_of_not_gt fun lt => gu.2 l lt u.gu
    exact lt_of_le_of_ne le fun h => (z.half ((z.depths E gu).2.mpr h)).ne same
  by_cases aligned : e = E
  · subst e
    obtain ⟨A,az,high⟩ := equalLift z eq f u pos gr lim bs top gu gv
    have exactB := (lag_stage u.lag f.ih f.below.le (omegaBaseSucc^[s] A)).mpr
      (by rw [succ_val,az,bs])
    rw [Function.iterate_succ_apply'] at high
    exact exactB.2 high
  let J := max E e
  let Y := R+bit l-bit J
  obtain ⟨jl,lo,hi,vy,gb,d,dj,gy⟩ := shift f u pos gr lim bs top gu gv el aligned
  obtain ⟨iy,b',q',k',s',i',first,walk,t,total⟩ :=
    newTrace f u pos gr bs depth kp gb jl vy
  have col : Column X V R Z Y v b' n l (hmax g) p J q' k' s' i' := by
    have a := u.prec
    have c := u.time
    have deep := z.deep
    refine ⟨jl.le,gUp gu.1 (le_max_left _ _),gUp gv.1 (le_max_right _ _),
      ?_,lo,hi,vy,iy,first,walk,?_,?_⟩
    · unfold Y; linarith [u.sum]
    · unfold J; omega
    · unfold J; omega
  exact (compare_columnW pureMatch steps f col wr).2.1.2 _ dj gy

/-! Finite case with `RoofStepsW`. Its `localR` and `θ = tail` give
the row fact (`rowWindow_of`). -/
set_option maxHeartbeats 1000000 in
theorem finite_caseTW (align : AlignWidth) (walk : Walk) (distance : Distance)
    (stage : PrefixStage) (meet : Meet) (prior : PriorVisit)
    (makeCut : Leaf_datum.MakeCutT) (lower : LowerFirst)
    (boundVisit : Leaf_datum.BoundVisitE) (pureMatch : PureMatch) (steps : RoofStepsW)
    (rigid : Rigid) (equalLift : EqualLiftN) (shift : Shift) (newTrace : NewTrace)
    (z : Normal C P v F g n D l X V) (h : Tail C P v F g n θ X V K)
    (eq : θ = Integration.tail P v g n) {d : Descent F K} {e : Descent (ref P v n) K}
    (wf : InteriorPrefix F d.p d.e) (wr : InteriorPrefix (ref P v n) e.p e.e)
    (c : Common P v F g n θ X V K d e) (fin : ¬ InfiniteLeftRank (ref P v n)) :
    False := by
  have a := anchors h wf wr c fin
  have localR := local_data align z (by rw [← eq]; exact c.stage.1)
  rw [← eq] at localR
  have lt : F+bit (K+1) < V := by
    refine lt_of_le_of_ne a.upper ?_
    intro same
    have roof : ref P v n - θ + bit (hmax g) = ref P v n + bit (K+1) := by
      linarith [h.FV]
    have one : ExactOmega V := same ▸ a.exactA
    have bad := reuse walk distance localR one c.stage.2.1 h.R_grid (by rw [roof]; exact a.below)
    rw [roof] at bad
    exact a.finite bad
  obtain ⟨ξ,k,proper,inf,early⟩ := prefix_meeting distance stage meet h c a lt
  obtain ⟨Z,b,p,q,k',s,i,⟨a',j',lag,-⟩,major,profile,first,tr,prec,time⟩ :=
    Leaf_datum.bound_of_pullT prior stage makeCut lower boundVisit z h eq fin lt k ξ proper inf early
  have lo := localR.widthOK.1
  have hi := localR.widthOK.2.1
  have fixed : Fixed P v X V (ref P v n-θ) Z n l (hmax g) p :=
    ⟨localR.ih,localR.fv,localR.band,localR.cut,z.deep,z.high,z.belowU,z.exactU,
      localR.below,by linarith,by linarith,major,localR.price,profile,⟨a',j',lag⟩⟩
  have deep := z.deep
  have col : Column X V (ref P v n-θ) Z (ref P v n-θ) v b n l (hmax g) p l q k' s i := by
    refine ⟨le_rfl,gAdd z.grid (grid_bit _),z.gridV,?_,fixed.baseR,le_rfl,?_,
      c.stage.2.1,first,tr,by omega,by omega⟩
    · linarith [localR.sum]
    · have wd : 0 < Integration.width v n := by rw [Integration.width_eq]; apply bit_pos
      linarith [localR.sum,z.high]
  exact twiceW pureMatch steps rigid equalLift shift newTrace z (by rw [eq]) fixed col
    (rowWindow_of localR (by rw [eq]))


end Consumers

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.rowWindow_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.split_window
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.roofStepsW_of_roofSteps
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.stageVisitsW_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.stageCountW_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.stageColumnsW_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.roofStagesW_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.roofStepsW_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.roofStepsW_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.compare_columnW
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.twiceW
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_splitwindow.finite_caseTW

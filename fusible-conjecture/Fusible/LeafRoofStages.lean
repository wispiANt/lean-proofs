-- `LeafRoofStages`: the leaf RoofStages of `ColumnCompare`,
-- proved from one named hypothesis StageColumns.
module

public import Fusible.ColumnCompare

@[expose] public section

/-!
`RoofStages` asks for effective columns, a successor/limit kind for
each actual V move, strictly decreasing successor targets visited after a step `t₀`,
and the count before `t₀`. Here the stage of each rounded V roof is the actual exact
ordered-Ω stage of `up V (bit j)`, and the following are proved, not assumed:

* `exact_stage_unique`: a point has one exact stage; so a hold keeps the stage and
  the last stage is `Z` (`stage_last`, "finishes at Z").
* the kind of every V move is forced by its stage: a successor stage moves to its
  predecessor, a limit stage cannot;
* the stages are antitone in `j`, strictly at each V move;
* `visit_order`: on the actual Y walk a smaller base is visited strictly later
  (`T` descends, "must have come via z"), so the successor targets are
  visited strictly after `t₀`.

Open (one named hypothesis, never an axiom): `StageColumns`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
open Integration (Fixed Column up)
open L_columncompare (RoofStages v_moves up_bounds)
noncomputable section

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ}

/-! ## Stages -/

/-- No occupied point lies strictly between `a` and `S a`. -/
theorem succ_le_of_lt {a w : ℚ} (fa : IsFusible a) (fw : IsFusible w) (lt : a < w) :
    S a ≤ w := by
  by_contra! h
  exact (succ_eq fa).2 w fw ⟨lt, h⟩

/-- A point has at most one exact ordered-Ω stage. -/
theorem exact_stage_unique {B B' : OmegaBase} {x : ℚ}
    (h : ExactOrderedOmegaDerivative B x) (h' : ExactOrderedOmegaDerivative B' x) :
    B.val = B'.val := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact h.2 (h'.1.mono (succ_le_of_lt B.2.1 B'.2.1 lt))
  · exact h'.2 (h.1.mono (succ_le_of_lt B'.2.1 B.2.1 gt))

/-- Rounding a grid-`j` point up on grid `j` returns it. -/
theorem up_of_grid {x : ℚ} {j : ℕ} (g : EnxLimit.Grid x j) : up x (bit j) = x := by
  obtain ⟨gu, lo, hi⟩ := up_bounds x j
  rcases lo.lt_or_eq with lt | eq
  · have := PullBack.bit_le_of_grid_lt g gu lt
    linarith
  · exact eq.symm

/-- The rounded V roof on grid `𝓛` is `V`, so its exact stage is `Z`. -/
theorem stage_last (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    {B : OmegaBase} (h : ExactOrderedOmegaDerivative B (up V (bit L))) : B.val = Z := by
  obtain ⟨B', e, h'⟩ := f.stage
  rw [up_of_grid u.gv] at h
  rw [exact_stage_unique h h', e]

/-! ## The actual walk descends -/

/-- Along a trace with floor at least one, `T` strictly decreases. -/
theorem trace_desc {f x w : ℚ} {D : ℕ} (one : 1 ≤ f) (tr : CellTrace f x D w) :
    ∀ t t', t < t' → t' ≤ D → T^[t'] x < T^[t] x := by
  induction tr with
  | nil => intro t t' lt le; omega
  | @step y e z hy tr ih =>
    intro t t' lt le
    have Ty : T y < y := T_lt (one.trans hy)
    obtain ⟨t', rfl⟩ : ∃ r, t' = r + 1 := ⟨t' - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    cases t with
    | zero =>
      rw [Function.iterate_zero_apply]
      rcases Nat.eq_zero_or_pos t' with h0 | hp
      · subst h0
        simpa using Ty
      · exact (ih 0 t' hp (by omega)).trans Ty
    | succ t =>
      rw [Function.iterate_succ_apply]
      exact ih t t' (by omega) (by omega)

theorem cellR_lt_cellR {a z : ℚ} (fa : IsFusible a) (fz : IsFusible z) (lt : a < z)
    (m m' : ℕ) : cellR a m < cellR z m' := by
  have sl : a + gapOf a ≤ z := succ_le_of_lt fa fz lt
  have g1 : 0 < gapOf a / 2^m := div_pos (gapOf_pos a) (by positivity)
  have g2 : gapOf z / 2^m' ≤ gapOf z :=
    div_le_self (gapOf_pos z).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
  unfold cellR
  linarith

/-- On an actual walk, a smaller occupied base is visited strictly later
("must have come via z"). -/
theorem visit_order {f x w a z : ℚ} {D t t' m m' : ℕ} (one : 1 ≤ f) (tr : CellTrace f x D w)
    (fa : IsFusible a) (fz : IsFusible z) (lt : a < z) (ht : t ≤ D) (ht' : t' ≤ D)
    (va : T^[t] x = cellR a m) (vz : T^[t'] x = cellR z m') : t' < t := by
  by_contra! le
  have c := cellR_lt_cellR fa fz lt m m'
  rcases le.lt_or_eq with lt' | eq
  · have := trace_desc one tr t t' lt' ht'
    rw [va, vz] at this
    linarith
  · rw [eq, vz] at va
    linarith

/-! ## The hypothesis -/

/-- **Hypothesis, stage columns.** For the rounded V roofs
`V_j = up V (bit j)`, `D' ≤ j ≤ 𝓛`:
* `z j` is the actual exact stage of `V_j`;
* the effective column `C` ends at `t₀ = 𝓛 - p` and grows by one at a
  hold;
* at a V move the stage drops to its predecessor at unchanged column (successor stage), or the stage is a limit, drops to `z - b_{C_j+1}` and the column grows
  by one;
* every stage is visited by the `Y` walk within its `s'` steps;
* unless the comparison is in its final configuration, some stage `z e` with only limit
  moves before it (`e = D'`; `e = D'+1`, the landing `A₀ - b_{C₀+1}`)
   is visited at a step `t ≥ K' - C₀`, `K' = h(b')+1+k'`.
Stage uniqueness, the kind of each move, antitone stages and the visit order are proved
below, not assumed. -/
def StageColumns : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L →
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

/-! ## The leaf -/

open Classical in
/-- **RoofStages** from the stage columns. -/
theorem roofStages_proved (h : StageColumns) : RoofStages := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl
  obtain ⟨z, C, stage, cL, hold, move, visit, count⟩ := h f u pos g dl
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
    exact exact_stage_unique hB' hB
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
    · exact (drop j dj jL (v_moves f u pos g dj (by omega) same)).le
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
    exact visit_order (by norm_num) u.walk (fz (j+1) (by omega) jL) (fz e de eL) lt ts t0s vt v₀
  · intro j j' dj jj j'L mv sc mv' sc'
    exact (drop j' (by omega) j'L mv').trans_le (antiLe (j+1) j' (by omega) jj j'L.le)

/-- The consumer slot `Integration.RoofSteps` from the stage columns (through
`L_columncompare.roofSteps_proved`). -/
theorem roofSteps_of (h : StageColumns) : Integration.RoofSteps :=
  L_columncompare.roofSteps_proved (roofStages_proved h)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.succ_le_of_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.exact_stage_unique
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.up_of_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.stage_last
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.trace_desc
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.cellR_lt_cellR
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.visit_order
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.roofStages_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_roofstages.roofSteps_of

-- `LeafStageVisits`: the hypothesis StageVisits of `LeafStageColumns`
-- proved from StageMoves (sibling `LeafStageMoves`) and two named hypotheses that
-- the argument states but no Lean statement carried: ColumnResolves and StageBound.
module

public import Fusible.LeafStageColumns
public import Fusible.WalkApi

@[expose] public section

/-! The argument: "All V stages occur on the Y walk with precision strictly above their effective
columns. Read backwards starting at N' > t₀. A hold improves the inequality. Undoing a
successor move from z to its predecessor a, C_j ≥ h(z) = h(a)+1. The visit at a has positive
index and must have come via z at unchanged precision, since b' ≥ z. In a limit move
a = z − b_k, k = C_j+1, z is on grid k−1. A skip over z would have to land in [a,z) on a grid
coarser than ν(z) ≤ k−1, impossible. A precision below k at z would already depart below a.
Thus the visit at z has precision at least k."

`visits_prec` is that backward reading on the actual walk `Column.walk`, by downward induction
on `j` from `𝓛` (where the stage is `Z`, visited at `s'` with precision `> t₀ = C 𝓛` by
`Column.prec`). The walk steps are the pure steps of `WalkApi` (`column_move`,
`limit_move`). The facts the argument uses about the column and the stages are hypotheses:

* `StageMoves` (sibling `LeafStageMoves`): the column and the moves;
* `ColumnResolves`: at a successor move
  `h(z_j) ≤ C_j`; at a limit move `z_j ∈ G_{C_j}`;
* `StageBound` ("both stages are bounded by b'", used): `z_j ≤ b'`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
open Integration (Fixed Column up)
open Leaf_stagecolumns (IsStages StageMoves StageVisits StageCount)
noncomputable section

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ}

/-! ## Pure cells on the actual walk -/

/-- A pure cell determines its base and index. -/
theorem cell_eq {a y : ℚ} {m n' : ℕ} (fa : IsFusible a) (fy : IsFusible y)
    (h : cellR a m = cellR y n') : a = y ∧ m = n' := by
  rcases lt_trichotomy a y with lt | rfl | gt
  · exact absurd h (Leaf_roofstages.cellR_lt_cellR fa fy lt m n').ne
  · exact ⟨rfl, Leaf_walkapi.cell_index_inj h⟩
  · exact absurd h (Leaf_roofstages.cellR_lt_cellR fy fa gt n' m).ne'

/-- One canonical step from a pure cell, read backwards: a column move from `S a`, or a
skip from a nonsuccessor `y` to `y - b_M`, `M = h(y)+1+n`, landing at index zero. -/
theorem step_back {y a : ℚ} {m n' : ℕ} (fy : IsFusible y) (fa : IsFusible a) (y0 : 0 < y)
    (h : T (cellR y n') = cellR a m) :
    (y = S a ∧ m = n' + 1) ∨ (¬ IsSucc y ∧ m = 0 ∧ a = y - bit (hmax y + 1 + n')) := by
  by_cases hs : IsSucc y
  · obtain ⟨c, fc, e⟩ := hs
    have ey : y = S c := e
    rw [ey, (Leaf_walkapi.column_move fc n').1] at h
    obtain ⟨ca, em⟩ := cell_eq fc fa h
    subst ca
    exact .inl ⟨ey, em.symm⟩
  · obtain ⟨fz, mv, _⟩ := Leaf_walkapi.limit_move fy y0 hs n'
    rw [mv] at h
    obtain ⟨e, e'⟩ := cell_eq fz fa h
    exact .inr ⟨hs, e'.symm, e.symm⟩

/-- Every value of the walk up to its end is at least two. -/
theorem walk_two {x : ℚ} (w : CellTrace 2 x s (cellR Z i)) (Z1 : 1 < Z) :
    ∀ t ≤ s, 2 ≤ T^[t] x := by
  intro t ts
  rcases ts.lt_or_eq with lt | rfl
  · exact Leaf_walkapi.trace_floor_before w t lt
  · rw [w.at_end]
    linarith [(ReferenceBit.cell_bounds Z i).1]

/-- A step of the walk taken from a pure cell, read backwards (`step_back`). -/
theorem walk_step {x y a : ℚ} {t m n' : ℕ} (w : CellTrace 2 x s (cellR Z i)) (Z1 : 1 < Z)
    (ts : t + 1 ≤ s) (fy : IsFusible y) (fa : IsFusible a)
    (hy : T^[t] x = cellR y n') (ha : T^[t+1] x = cellR a m) :
    (y = S a ∧ m = n' + 1) ∨ (¬ IsSucc y ∧ m = 0 ∧ a = y - bit (hmax y + 1 + n')) := by
  have two := walk_two w Z1 (t+1) ts
  rw [Function.iterate_succ_apply', hy] at two ha
  have := Leaf_walkapi.T_cell_lt fy n'
  exact step_back fy fa (by linarith) ha

/-- Every value of the actual walk from `𝒞(b,k)` is a pure cell (`pure_step`). -/
theorem walk_cells (fb : IsFusible b) (w : CellTrace 2 (cellR b k) s (cellR Z i)) (Z1 : 1 < Z) :
    ∀ t ≤ s, ∃ y m, IsFusible y ∧ T^[t] (cellR b k) = cellR y m := by
  intro t
  induction t with
  | zero => intro _; exact ⟨b, k, fb, rfl⟩
  | succ t ih =>
    intro ts
    obtain ⟨y, m, fy, e⟩ := ih (by omega)
    have two := walk_two w Z1 (t+1) ts
    rw [Function.iterate_succ_apply', e] at two ⊢
    have := Leaf_walkapi.T_cell_lt fy m
    obtain ⟨z, k', fz, -, hz, -⟩ := Leaf_walkapi.pure_step fy (by linarith) m
    exact ⟨z, k', fz, hz⟩

/-- Along the walk the bases do not increase. -/
theorem walk_base_anti {x y y' : ℚ} {t t' m m' : ℕ} (w : CellTrace 2 x s (cellR Z i))
    (tt : t ≤ t') (ts : t' ≤ s) (fy : IsFusible y) (fy' : IsFusible y')
    (hy : T^[t] x = cellR y m) (hy' : T^[t'] x = cellR y' m') : y' ≤ y := by
  by_contra! lt
  rcases tt.lt_or_eq with lt' | rfl
  · have := Leaf_roofstages.trace_desc (by norm_num) w t t' lt' ts
    rw [hy, hy'] at this
    linarith [Leaf_roofstages.cellR_lt_cellR fy fy' lt m m']
  · rw [hy] at hy'
    exact absurd (cell_eq fy fy' hy').1 lt.ne

/-! ## The backward reading -/

/-- **Stage visits with precision.** For the actual stages `z` and any column `C`
obeying the `StageMoves` rules, if the column resolves the stage at each move and every stage
is at most `b'`, then every stage `z_j`, `D' ≤ j ≤ 𝓛`, is visited by the actual `Y` walk within
`s'` steps at a pure cell whose precision `h(z_j)+1+m` is strictly above `C_j`. -/
theorem visits_prec (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) (z : ℕ → ℚ) (C : ℕ → ℕ) (hz : IsStages V d L z)
    (cL : C L + p = L)
    (hold : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1)
    (move : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
      (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1))
    (res : ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
      (z j = S (z (j+1)) → hmax (z j) ≤ C j) ∧ (Limit (z j) → EnxLimit.Grid (z j) (C j)))
    (bd : ∀ j, d ≤ j → j ≤ L → z j ≤ b) :
    ∀ j, d ≤ j → j ≤ L →
      ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m ∧ C j < hmax (z j) + 1 + m := by
  have fb : IsFusible b := u.lag.1
  have Z1 : 1 < Z := f.major
  have w := u.walk
  have fz : ∀ j, d ≤ j → j ≤ L → IsFusible (z j) := fun j dj jL => by
    obtain ⟨B, e, _⟩ := hz j dj jL
    exact e ▸ B.2.1
  have cells := walk_cells fb w Z1
  -- the last stage is Z, the end of the walk, at precision above t₀ = C 𝓛
  have top : d ≤ L →
      ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z L) m ∧ C L < hmax (z L) + 1 + m := by
    intro dL
    obtain ⟨B, e, hB⟩ := hz L dL le_rfl
    have zL : z L = Z := by rw [← e]; exact Leaf_roofstages.stage_last f u hB
    refine ⟨s, le_rfl, i, ?_, ?_⟩
    · rw [w.at_end, zL]
    · rw [zL]
      have := u.prec
      have := f.deep
      omega
  -- one transition, read backwards
  have step : ∀ j, d ≤ j → j < L →
      (∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z (j+1)) m ∧ C (j+1) < hmax (z (j+1)) + 1 + m) →
      ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m ∧ C j < hmax (z j) + 1 + m := by
    intro j dj jL ⟨t, ts, m, vt, pr⟩
    have fj := fz j dj jL.le
    have fa := fz (j+1) (by omega) jL
    by_cases same : up V (bit j) = up V (bit (j+1))
    · -- a hold keeps the stage and improves the inequality
      have keep : z (j+1) = z j := by
        obtain ⟨B, eB, hB⟩ := hz j dj jL.le
        obtain ⟨B', eB', hB'⟩ := hz (j+1) (by omega) jL
        rw [same] at hB
        rw [← eB, ← eB']
        exact Leaf_roofstages.exact_stage_unique hB' hB
      have := hold j dj jL same
      rw [keep] at vt pr
      exact ⟨t, ts, m, vt, by omega⟩
    have mv := L_columncompare.v_moves f u pos g dj jL same
    obtain ⟨rs, rl⟩ := res j dj jL mv
    have bj := bd j dj jL.le
    rcases move j dj jL mv with ⟨sz, cc⟩ | ⟨lim, za, cc⟩
    · -- successor move: the visit at the predecessor has positive index and came via z
      have hzC := rs sz
      have hS : hmax (z j) = hmax (z (j+1)) + 1 := by
        have := (Leaf_walkapi.column_move fa 0).2
        rw [sz]
        omega
      have lt : z (j+1) < z j := by
        rw [sz]
        show z (j+1) < z (j+1) + gapOf (z (j+1))
        linarith [gapOf_pos (z (j+1))]
      cases t with
      | zero =>
        exfalso
        rw [Function.iterate_zero_apply] at vt
        have := (cell_eq fb fa vt).1
        linarith
      | succ t =>
        obtain ⟨y, n', fy, hy⟩ := cells t (by omega)
        rcases walk_step w Z1 ts fy fa hy vt with ⟨ey, em⟩ | ⟨_, m0, _⟩
        · refine ⟨t, by omega, n', ?_, by omega⟩
          rw [hy, ey, ← sz]
        · omega
    · -- limit move a = z - b_k, k = C_j+1: the walk reaches z, at precision at least k
      have gz := rl lim
      have bk := bit_pos (C j + 1)
      have aLt : z (j+1) < z j := by rw [za]; linarith
      classical
      have ex : ∃ τ, ∃ y m', IsFusible y ∧ y < z j ∧ T^[τ] (cellR b k) = cellR y m' :=
        ⟨t, _, m, fa, aLt, vt⟩
      have τt : Nat.find ex ≤ t := Nat.find_min' ex ⟨_, m, fa, aLt, vt⟩
      obtain ⟨w', m'', fw, wz, hw⟩ := Nat.find_spec ex
      have ne0 : Nat.find ex ≠ 0 := by
        intro h0
        rw [h0, Function.iterate_zero_apply] at hw
        have := (cell_eq fb fw hw).1
        linarith
      obtain ⟨τ, hτ⟩ : ∃ τ, Nat.find ex = τ + 1 := ⟨Nat.find ex - 1, by omega⟩
      rw [hτ] at hw τt
      have notLow := Nat.find_min ex (show τ < Nat.find ex by omega)
      obtain ⟨y, n', fy, hy⟩ := cells τ (by omega)
      have zy : z j ≤ y := by
        by_contra! h
        exact notLow ⟨y, n', fy, h, hy⟩
      have aw : z (j+1) ≤ w' := walk_base_anti w τt (by omega) fw fa hw vt
      rcases walk_step w Z1 (by omega) fy fw hy hw with ⟨ey, _⟩ | ⟨_, _, ew⟩
      · -- a column move cannot pass the occupied z
        exfalso
        have Sw := Leaf_roofstages.succ_le_of_lt fw fj wz
        have h1 : z j ≤ S w' := by rw [← ey]; exact zy
        have e : z j = S w' := le_antisymm h1 Sw
        exact lim.2.2 ⟨w', fw, e⟩
      · rcases zy.lt_or_eq with lt | eq
        · -- a skip over z is impossible
          exfalso
          by_cases MC : C j ≤ hmax y + 1 + n'
          · have gzM := gUp gz MC
            have gyM := Splits.gridF fy (show hmax y ≤ hmax y + 1 + n' by omega)
            have := PullBack.bit_le_of_grid_lt gzM gyM lt
            linarith
          · have gbM : EnxLimit.Grid (bit (hmax y + 1 + n')) (hmax y + 1 + n') := gPow _ _ le_rfl
            have gyM := Splits.gridF fy (show hmax y ≤ hmax y + 1 + n' by omega)
            have gwC : EnxLimit.Grid w' (C j) := by
              rw [ew]
              exact gUp (gSub gyM gbM) (by omega)
            have := PullBack.bit_le_of_grid_lt gwC gz wz
            have := bit_succ (C j)
            have := bit_pos (C j)
            linarith
        · -- the walk visits z at τ; a precision below k would depart below a
          refine ⟨τ, by omega, n', by rw [hy, eq], ?_⟩
          by_contra! le
          rw [← eq] at ew
          have := bit_lt (show hmax (z j) + 1 + n' < C j + 1 by omega)
          linarith
  have main : ∀ r j, d ≤ j → j + r = L →
      ∃ t ≤ s, ∃ m, T^[t] (cellR b k) = cellR (z j) m ∧ C j < hmax (z j) + 1 + m := by
    intro r
    induction r with
    | zero =>
      intro j dj e
      obtain rfl : j = L := by omega
      exact top dj
    | succ r ih =>
      intro j dj e
      exact step j dj (by omega) (ih (j+1) (by omega) (by omega))
  intro j dj jL
  exact main (L - j) j dj (by omega)

/-! ## Named hypotheses (never axioms) -/

/-- **Hypothesis, the effective column resolves the
stage.** For the actual stages and any column obeying the `StageMoves` rules: at a successor
move `C_j ≥ h(z_j)` ("C_j ≥ h(z) = h(a)+1"); at a limit move `z_j` lies on grid `C_j`
("z is on grid k−1", `k = C_j+1`; "C_j resolves z"). `LeafColumnResolves` proves this in `columnResolves_proved`. -/
def ColumnResolves : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ (z : ℕ → ℚ) (C : ℕ → ℕ), IsStages V d L z →
  C L + p = L →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) → C (j+1) = C j + 1) →
  (∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) ∧ C (j+1) = C j) ∨
    (Limit (z j) ∧ z (j+1) = z j - bit (C j + 1) ∧ C (j+1) = C j + 1)) →
  ∀ j, d ≤ j → j < L → up V (bit j) = up V (bit (j+1)) + bit (j+1) →
    (z j = S (z (j+1)) → hmax (z j) ≤ C j) ∧ (Limit (z j) → EnxLimit.Grid (z j) (C j))

/-- **Hypothesis, stages below b'.** Every actual stage is at
most `b'` ("Pairing either roof with the other's floor now gives a legal split at Q. Hence
both stages are bounded by b'"). `LeafLegalSplits` proves this under `SplitWindow`, and `LeafSplitWindow` supplies the window facts from `RowWindow`. -/
def StageBound : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L → ∀ z : ℕ → ℚ, IsStages V d L z →
  ∀ j, d ≤ j → j ≤ L → z j ≤ b

/-! ## The hypothesis StageVisits and its consumers -/

/-- **StageVisits** from StageMoves, ColumnResolves and StageBound. -/
theorem stageVisits_proved (mv : StageMoves) (rs : ColumnResolves) (bd : StageBound) :
    StageVisits := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dl z hz j dj jL _
  obtain ⟨C, cL, hold, move⟩ := mv f u pos g dl z hz
  obtain ⟨t, ts, m, vt, _⟩ := visits_prec f u pos g z C hz cL hold move
    (rs f u pos g dl z C hz cL hold move) (bd f u pos g dl z hz) j dj jL
  exact ⟨t, ts, m, vt⟩

/-- `Leaf_roofstages.StageColumns` with StageVisits discharged. -/
theorem stageColumns_of (mv : StageMoves) (rs : ColumnResolves) (bd : StageBound)
    (cnt : StageCount) : Leaf_roofstages.StageColumns :=
  Leaf_stagecolumns.stageColumns_proved mv (stageVisits_proved mv rs bd) cnt

/-- The consumer slot `Integration.RoofSteps` with StageVisits discharged. -/
theorem roofSteps_of (mv : StageMoves) (rs : ColumnResolves) (bd : StageBound)
    (cnt : StageCount) : Integration.RoofSteps :=
  Leaf_stagecolumns.roofSteps_of mv (stageVisits_proved mv rs bd) cnt

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.cell_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.step_back
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.walk_cells
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.walk_base_anti
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.visits_prec
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.stageVisits_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.stageColumns_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagevisits.roofSteps_of

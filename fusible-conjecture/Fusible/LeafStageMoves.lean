-- `LeafStageMoves`: the hypothesis StageMoves of `LeafStageColumns`,
-- proved outright.
module

public import Fusible.LeafStageColumns
public import Fusible.S3Core
public import Fusible.LeafSucc

@[expose] public section

/-!
**StageMoves.** "For a roof of stage z, lag a and terminal index i,
the effective column `C_j = j − a − [i>0]` resolves z … A hold increases it by one. A move
gives in `a+[i>0]` strict steps `z+1−b_{C_j+1}`. A successor stage drops to its predecessor
at unchanged effective column. A limit stage above 1 drops to `z−b_{C_j+1}` and adds one
column." Here:

* the lag `a`, index `i` and stage `z` of a rounded V roof `V_j` on grid `j` are those of
  its ceiling core (`S3Core.CeilingCore`), and `C_j = clock j a i − 1`
  (`clock j a i = j+1−a−[i>0]`); by `lag_unique` the choice of core does not matter;
* `lowered`: lowering a lagged point on grid `g` by `b_{g+1}` carries the half tick through
  the `a` strict charts and one more step at positive index, ending at
  `z + 1 − b_{g+1−a−[i>0]}` ("A move gives in a+[i>0] strict steps z+1−b_{C_j+1}");
* `endpoint`: that point is a bottom cell — of the predecessor at positive index if `z` is a
  successor, the translate of `z − b_m` if `z` is a limit; `stop_unique` then reads off the
  stage, lag and index of the lowered roof (so stage 1 needs no separate case: no core of the
  lowered roof could exist);
* `C 𝓛 + p = 𝓛` is the same carry at depth `H`: `Fixed.lag` is the lag of
  `V − b_H`, which is therefore `a + [i>0]` for the lag `a`, index `i` of `V = V_𝓛`.

`LeafSucc` supplies `carry` and `half_inside`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le)
open Integration (Fixed Column up)
open L_columncompare (up_bounds)
open Leaf_stagecolumns (IsStages StageMoves roof_lt)
noncomputable section

/-! ## Cell identities and the half-tick carry

The cell identities (`bit_two`, `cell_low`, `cell_zero`, `cell_edge`, `gap_bit`, `sj_succ`, `half_inside`,
`carry`) are imported from `LeafSucc`, not restated. -/

theorem bit_eq (m : ℕ) : bit m = 1 / 2 ^ m := rfl

open Leaf_limitmove (bit_two cell_low cell_zero cell_edge gap_bit sj_succ half_inside carry)

theorem sj_zero (a : ℚ) : Splits.sj a 0 = a := by
  unfold Splits.sj; simp

/-! ## A lowered roof -/

/-- `[i>0]`. -/
def ind (i : ℕ) : ℕ := if 0 < i then 1 else 0

/-- **A move.** A point `A` on grid `g` with strict lag `p` to the cell `C(α,i)`,
lowered by `b_{g+1}`, reaches `α + 1 − b_{g+1−p−[i>0]}` in `p + [i>0]` strict steps. -/
theorem lowered {A α : ℚ} {p i g : ℕ} (fα : IsFusible α) (one : 1 ≤ α)
    (w : InteriorPrefix A p (cellR α i)) (gA : EnxLimit.Grid A g) :
    p + ind i ≤ g ∧
      InteriorPrefix (A - bit (g+1)) (p + ind i) (α + 1 - bit (g + 1 - p - ind i)) := by
  obtain ⟨hpk, gC, w'⟩ := carry w gA
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    simp only [ind, lt_irrefl, if_false, Nat.add_zero, Nat.sub_zero]
    rw [cell_zero] at w'
    exact ⟨hpk, w'⟩
  · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
    simp only [ind, Nat.succ_pos, if_true]
    -- the cell C(α,i) is on grid g−p, so its index is resolved there
    have hz1 : hmax α + 1 + (i0+1) ≤ g - p := by
      by_contra hlt
      obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, hmax α + 1 ≤ M ∧ g - p ≤ M ∧ M < hmax α + 1 + (i0+1) :=
        ⟨max (hmax α + 1) (g - p), le_max_left _ _, le_max_right _ _, max_lt (by omega) (by omega)⟩
      have g1 : EnxLimit.Grid (α + gapOf α + 1) M := by
        rw [gap_bit]
        exact gAdd (gAdd (gUp (Splits.gridF fα le_rfl) (by omega)) (gPow _ _ (by omega))) (gOne _)
      have g2 : EnxLimit.Grid (bit (hmax α + 1 + (i0+1))) M := by
        have := gSub g1 (gUp gC hM2)
        rwa [← cell_low, sub_sub_cancel] at this
      rw [bit_eq, show hmax α + 1 + (i0+1) = (hmax α + (i0+1)) + 1 by ring] at g2
      exact Splits.not_grid_half _ (gUp g2 (by omega))
    have hb : bit (g+1-p) ≤ bit (hmax α + 1 + (i0+1) + 1) := Theorem6.bit_le (by omega)
    have w₂ := bit_two (hmax α + 1 + (i0+1))
    have w₁ := bit_two (hmax α + 1 + i0)
    have bp := bit_pos (hmax α + 1 + (i0+1) + 1)
    set q1 := cellR α (i0+1) - bit (g+1-p) with hq1
    have cz := cell_low α (i0+1)
    have cz0 := cell_low α i0
    have lo : Theorem6.edge α i0 < q1 := by
      rw [← cell_edge, hq1, ← cz, ← cz0]
      rw [show hmax α + 1 + (i0+1) = hmax α + 1 + i0 + 1 by ring] at w₂ hb ⊢
      linarith [bit_pos (hmax α + 1 + i0 + 1 + 1)]
    have up' : q1 < Theorem6.edge α (i0+1) := by
      rw [← cell_edge, hq1]; linarith [bit_pos (g+1-p)]
    have q2 : 2 ≤ q1 := by
      have ge : α + 1 ≤ Theorem6.edge α i0 := by
        unfold Theorem6.edge Theorem6.S
        have := div_le_self (gapOf_pos α).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := i0))
        linarith
      linarith
    have nb : ¬ Bottom q1 := by
      intro bot
      obtain ⟨w, n', fw, e⟩ := bottom_iff.mp bot
      have l1 := window_labels fα lo.le up'
      have l2 := window_labels fw e.ge (e ▸ Theorem6.edge_strict w (Nat.lt_succ_self n'))
      have hw : w = α := l2.1.symm.trans l1.1
      have hn : n' = i0 := l2.2.symm.trans l1.2
      rw [e, hw, hn] at lo
      exact lt_irrefl _ lo
    have e3 : bit (g - p) = bit (g + 1 - p) * 2 := by
      rw [show g + 1 - p = (g - p) + 1 by omega, bit_two]
    have Tq : T q1 = α + 1 - bit (g + 1 - p - 1) := by
      rw [show g + 1 - p - 1 = g - p by omega, T_eq (Theorem6.iv_of_edges fα lo.le up'), e3, hq1]
      unfold partner cellR
      simp only [Theorem6.S]
      rw [pow_succ]
      field_simp
      ring
    exact ⟨by omega, StrictCharts.append w' (.step q2 nb (Tq ▸ .nil _))⟩

/-! ## Ceiling cores of the rounded roofs -/

open S3Core (CeilingCore clock)

variable {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ}

theorem clock_pos {P v A : ℚ} {k : ℕ} (c : CeilingCore P v A k) : 1 ≤ clock k c.p c.i := by
  obtain ⟨e, he⟩ := least_exists c.lag.1
  have := c.depth e he
  omega

theorem clock_eq {P v A : ℚ} {k : ℕ} (c : CeilingCore P v A k) :
    clock k c.p c.i = k + 1 - c.p - ind c.i := by
  unfold clock ind; rfl

/-- **The endpoint of a move is a bottom cell.** For `m` at least the clock, the point
`z + 1 − b_m` is a cell of the predecessor at positive index when the stage `z` is a
successor, and the translate of `z − b_m` when `z` is a limit. -/
theorem endpoint {P v A : ℚ} {k m : ℕ} (c : CeilingCore P v A k) (km : clock k c.p c.i ≤ m) :
    ∃ y E, IsFusible y ∧ c.stage + 1 - bit m = cellR y E ∧
      ((c.j = 0 ∧ Limit c.stage ∧ y = c.stage - bit m ∧ E = 0) ∨
       (0 < c.j ∧ c.stage = S y ∧ 0 < E)) := by
  have fa := c.limit.1
  rcases Nat.eq_zero_or_pos c.j with hj | hj
  · have hz : c.stage = c.core := by rw [← c.run, hj, sj_zero]
    have lz : Limit c.stage := hz ▸ c.limit
    obtain ⟨e, he⟩ := least_exists c.lag.1
    have de := c.depth e he
    have gz : EnxLimit.Grid c.stage (m - 1) := gUp he.1 (by omega)
    have fy := S3Core.departure_fusible lz gz
    rw [show m - 1 + 1 = m by have := clock_pos c; omega] at fy
    refine ⟨c.stage - bit m, 0, fy, ?_, .inl ⟨hj, lz, rfl, rfl⟩⟩
    rw [cell_zero]; ring
  · obtain ⟨j0, hj0⟩ : ∃ j0, c.j = j0 + 1 := ⟨c.j - 1, by omega⟩
    have fzm := Splits.sj_fus fa j0
    have zS : c.stage = Splits.sj c.core j0 + gapOf (Splits.sj c.core j0) := by
      rw [← c.run, hj0, sj_succ fa]
    have rc := c.run_clock hj
    have hm : hmax (Splits.sj c.core j0) = hmax c.core + j0 := fzm.2
    refine ⟨Splits.sj c.core j0, m - 1 - hmax (Splits.sj c.core j0), fzm.1, ?_,
      .inr ⟨hj, zS, by omega⟩⟩
    rw [zS, ← cell_low, show hmax (Splits.sj c.core j0) + 1 + (m - 1 - hmax (Splits.sj c.core j0))
      = m by omega]

/-- **The lowered roof.** If `A` on grid `k ≤ g` has ceiling core `c`, the
strict lag of `A − b_{g+1}` stops after `c.p + [c.i>0]` steps at the endpoint cell. -/
theorem lowered_stop {P v A : ℚ} {k g : ℕ} (c : CeilingCore P v A k) (gA : EnxLimit.Grid A k)
    (kg : k ≤ g) {a : ℚ} {d e : ℕ} (fa : IsFusible a)
    (w : InteriorPrefix (A - bit (g+1)) d (cellR a e)) :
    d = c.p + ind c.i ∧
      ∃ y E, IsFusible y ∧ a = y ∧ e = E ∧ c.stage + 1 - bit (g + 1 - c.p - ind c.i) = cellR y E ∧
      ((c.j = 0 ∧ Limit c.stage ∧ y = c.stage - bit (g + 1 - c.p - ind c.i) ∧ E = 0) ∨
       (0 < c.j ∧ c.stage = S y ∧ 0 < E)) := by
  obtain ⟨le, pre⟩ := lowered c.lag.1 c.lag.2.1 c.lag.2.2 (gUp gA kg)
  have cp := clock_pos c
  have ce := clock_eq c
  obtain ⟨y, E, fy, ey, rest⟩ := endpoint c (m := g + 1 - c.p - ind c.i) (by omega)
  rw [ey] at pre
  obtain ⟨hd, he⟩ := stop_unique pre w (.inr (cell_bottom fy E)) (.inr (cell_bottom fa e))
  obtain ⟨ya, Ee⟩ := ReferenceBit.cell_unique fy fa he
  exact ⟨hd.symm, y, E, fy, ya.symm, Ee.symm, ey, rest⟩

/-! ## The effective column -/

open Classical in
/-- The effective column of a point `A` read on grid `k`: `clock k a i − 1 = k − a − [i>0]`
for the lag `a` and terminal index `i` of its ceiling core. -/
def col (P v A : ℚ) (k : ℕ) : ℕ :=
  if h : Nonempty (CeilingCore P v A k) then clock k h.some.p h.some.i - 1 else 0

theorem col_eq {P v A : ℚ} {k : ℕ} (c : CeilingCore P v A k) :
    col P v A k = clock k c.p c.i - 1 := by
  have h : Nonempty (CeilingCore P v A k) := ⟨c⟩
  unfold col
  rw [dif_pos h]
  obtain ⟨e1, -, e2⟩ := lag_unique h.some.lag c.lag
  rw [e1, e2]

/-- Every rounded V roof on `[D', 𝓛]` has a ceiling core on its grid. -/
theorem core_at (f : Fixed P v X V R Z n l H p) (u : Column X V R Z Y v b n l H p L q k s i)
    (pos : 0 < q) (g : LeastGrid Y d) {j : ℕ} (dj : d ≤ j) (jL : j ≤ L) :
    Nonempty (CeilingCore P v (up V (bit j)) j) := by
  obtain ⟨B₀, _, hV⟩ := f.stage
  obtain ⟨gVj, lo, hi⟩ := up_bounds V j
  have inf : InfiniteLeftRank (up V (bit j)) :=
    infinite_rank_round_up_unconditional hV.1.infinite gVj lo hi
  have lt := roof_lt f u pos g dj jL
  exact S3Core.ceiling_core f.ih (by linarith [f.cap]) lt.le inf gVj

/-- The stage in `IsStages` is the stage of any ceiling core. -/
theorem stage_eq {V : ℚ} {d L j : ℕ} {z : ℕ → ℚ} (hz : IsStages V d L z) (dj : d ≤ j) (jL : j ≤ L)
    {P v : ℚ} (c : CeilingCore P v (up V (bit j)) j) : z j = c.stage := by
  obtain ⟨B, hB, ex⟩ := hz j dj jL
  rw [← hB, (c.exact_stage B).1 ex]

/-! ## The hypothesis, proved -/

/-- **StageMoves, proved.** -/
theorem stageMoves_proved : StageMoves := by
  intro P v X V R Z Y b n l H p L q k s i d f u pos g dL z hz
  refine ⟨fun j => col P v (up V (bit j)) j, ?_, ?_, ?_⟩
  · -- `C 𝓛 + p = 𝓛`: the lag of `V − b_H` is `a + [i>0]` for `V = V_𝓛`
    obtain ⟨c⟩ := core_at f u pos g dL le_rfl
    obtain ⟨a, e, lag⟩ := f.lag
    have gA : EnxLimit.Grid (up V (bit L)) L := (up_bounds V L).1
    have Lg : L ≤ H - 1 := by have := u.length; have := f.deep; omega
    have w := lag.2.2
    rw [← Leaf_roofstages.up_of_grid u.gv, show H = H - 1 + 1 by have := f.deep; omega] at w
    obtain ⟨hd, -⟩ := lowered_stop c gA Lg lag.1 w
    have cp := clock_pos c
    have ce := clock_eq c
    show col P v (up V (bit L)) L + p = L
    rw [col_eq c]
    omega
  · -- a hold: the same point, one grid finer
    intro j dj jL e
    obtain ⟨c⟩ := core_at f u pos g dj jL.le
    obtain ⟨c'⟩ := core_at f u pos g (by omega : d ≤ j+1) jL
    show col P v (up V (bit (j+1))) (j+1) = col P v (up V (bit j)) j + 1
    rw [col_eq c, col_eq c']
    have lag' : StrictLag (up V (bit j)) c'.p c'.stage c'.i := by rw [e]; exact c'.lag
    obtain ⟨e1, -, e2⟩ := lag_unique c.lag lag'
    have hp : c'.p = c.p := by rw [e1]
    have hi : ind c'.i = ind c.i := by rw [e2]
    have cp := clock_pos c
    have ce := clock_eq c
    have ce' := clock_eq c'
    omega
  · -- a move: successor stage or limit stage
    intro j dj jL e
    obtain ⟨c⟩ := core_at f u pos g dj jL.le
    obtain ⟨c'⟩ := core_at f u pos g (by omega : d ≤ j+1) jL
    have gA : EnxLimit.Grid (up V (bit j)) j := (up_bounds V j).1
    have w : InteriorPrefix (up V (bit j) - bit (j+1)) c'.p (cellR c'.stage c'.i) := by
      rw [e, add_sub_cancel_right]; exact c'.lag.2.2
    obtain ⟨hd, y, E, fy, ya, Ee, -, rest⟩ := lowered_stop c gA le_rfl c'.lag.1 w
    have zj := stage_eq hz dj jL.le c
    have zj' := stage_eq hz (by omega : d ≤ j+1) jL c'
    have cp := clock_pos c
    have ce := clock_eq c
    have ce' := clock_eq c'
    show (z j = S (z (j+1)) ∧ col P v (up V (bit (j+1))) (j+1) = col P v (up V (bit j)) j) ∨
      (Limit (z j) ∧ z (j+1) = z j - bit (col P v (up V (bit j)) j + 1) ∧
        col P v (up V (bit (j+1))) (j+1) = col P v (up V (bit j)) j + 1)
    rw [col_eq c, col_eq c', zj, zj', ya]
    rcases rest with ⟨-, lz, hy, hE⟩ | ⟨-, hS, hE⟩
    · right
      have i0 : c'.i = 0 := by omega
      refine ⟨lz, ?_, ?_⟩
      · rw [hy]; congr 2; omega
      · have h0 : ind c'.i = 0 := by simp [ind, i0]
        omega
    · left
      have i1 : 0 < c'.i := by omega
      refine ⟨hS, ?_⟩
      have h1 : ind c'.i = 1 := by simp [ind, i1]
      omega

/-- **StageColumns** with `StageMoves` discharged. -/
theorem stageColumns_of (vis : Leaf_stagecolumns.StageVisits) (cnt : Leaf_stagecolumns.StageCount) :
    Leaf_roofstages.StageColumns :=
  Leaf_stagecolumns.stageColumns_proved stageMoves_proved vis cnt

/-- The consumer slot `Integration.RoofSteps` from the two remaining fields. -/
theorem roofSteps_of (vis : Leaf_stagecolumns.StageVisits) (cnt : Leaf_stagecolumns.StageCount) :
    Integration.RoofSteps :=
  Leaf_stagecolumns.roofSteps_of stageMoves_proved vis cnt

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves.lowered
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves.endpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves.lowered_stop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves.col_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves.stageMoves_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves.stageColumns_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_stagemoves.roofSteps_of

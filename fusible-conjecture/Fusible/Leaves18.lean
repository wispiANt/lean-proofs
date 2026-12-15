-- discharging Leaves17.CrossAbove (on a crossing).
-- Downstream of Leaves17 (unchanged).
module

public import Fusible.Leaves17

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves18
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach Leaves15 Leaves16 Leaves17
open Leaf_legcross (pairY pairY_fus pairY_stepL xsj_lt proj_low frame_cross_low)
noncomputable section

/-! ## 1. Zero carry, top above v, crossing `a < β`

On a crossing `b = a`-side ordering collapses: `b ≤ a < β ≤ α`, every pair is within one, lag zero and
the projection is `pairY`. Both runs are positive. Order 2 (`(α, S^i b)` then `(S^i a, b)`) needs no
`β ≤ a` and is entered exactly as in `rows_above_noncross` (both runs). Order 1 is **not** packed as
the frames `(S^i a, β)` and `(a, S^i b)` (`beta_frames`, `mate_frames` need `β ≤ a`, false here).
Instead its corner `U = (a, β)` is a limit (limit mate a) strictly below the top, so at or below v,
and on grid M (the top is, and each A-removal drops by `b_{h(a)+i+2}` with `h(α)+1 ≤ m_A ≤ M`).
It is visited from v at precision M, and the **full** B run at the limit mate a (`cross_walk_gain`
with larger index 0 and the actual `j_B`) reaches the frame at `P1 ≥ M + j_B`. That is an `Entry1`
with `i1 = 0` (the truncated mate family is the frame alone). The margins are then direct; the time
test at zero carry uses only the actual entry count, no GainV. -/

section CrossSec
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag Leaf_abovev Leaf_abovev2

/-- **A positive larger run fits its clock** (positive run members have depth equal to height,
below the clock): `h(a) + j_A + 1 ≤ m_A`. -/
theorem runA_height (fr : Frame P v X V H k) (ja : 0 < fr.cA.j) :
    hmax fr.cA.core + fr.cA.j + 1 ≤ S3Core.clock k fr.cA.p fr.cA.i := by
  have fa : IsFusible fr.cA.core := fr.cA.limit.1
  obtain ⟨gα, cpos⟩ := stage_grid fr.cA
  have sα : IsSucc (Splits.sj fr.cA.core (fr.cA.j - 1 + 1)) := Theorem6.run_point_succ' fa _
  rw [show fr.cA.j - 1 + 1 = fr.cA.j by omega, fr.cA.run] at sα
  have hα : hmax fr.cA.stage ≤ S3Core.clock k fr.cA.p fr.cA.i - 1 := by
    obtain ⟨p, fp, ep⟩ := sα
    by_contra h
    have c := succ_choice fp (S3Core.clock k fr.cA.p fr.cA.i - 1) (by rw [← ep]; omega)
    rw [← ep] at c
    exact c gα
  have e := hmax_sj fa fr.cA.j
  rw [fr.cA.run] at e
  omega

/-- **The larger run at a fixed partner stays on a grid** (an A-removal `i+1 → i` drops the
projection by `b_{h(a)+i+2}`; on a crossing `pairY_stepL`). -/
theorem cross_L_grid {a c : ℚ} {j g : ℕ} (hg : hmax a + j + 1 ≤ g)
    (top : EnxLimit.Grid (pairY (Splits.sj a j) c) g) :
    ∀ i ≤ j, EnxLimit.Grid (pairY (Splits.sj a i) c) g := by
  have key : ∀ d i, j - i = d → i ≤ j → EnxLimit.Grid (pairY (Splits.sj a i) c) g := by
    intro d
    induction d with
    | zero =>
      intro i e hi
      obtain rfl : i = j := by omega
      exact top
    | succ d ih =>
      intro i e hi
      have g1 := ih (i + 1) (by omega) (by omega)
      rw [← pairY_stepL]
      exact gSub g1 (gUp (plan_bit_grid _) (by omega))
  exact fun i hi => key _ i rfl hi

/-- **Order 1 on a crossing from its corner**: `U = (a, β)` is visited from v at
precision M and the full smaller run at the limit mate a gains `j_B`, reaching the frame. -/
theorem cross_order1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y)
    (cross : fr.cA.core < R0.b.val) :
    0 < fr.cA.j ∧ 0 < fr.cB.j ∧ ∃ P1, M v n + fr.cB.j ≤ P1 ∧ ∃ c, Reach v n fr.Y P1 c := by
  have fv := data.fv
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  obtain ⟨-, gR0, zR⟩ := above_entry data hk fr he R0 R0a R0b hR
  have gR : EnxLimit.Grid R0.Y (M v n) := gUp gR0 kM
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have crossB : fr.cA.core < Splits.sj fr.cB.core fr.cB.j := by rw [← R0b]; exact cross
  obtain ⟨-, ba, hY⟩ := frame_cross_low data fr crossB
  have aP : fr.cA.core + 1 ≤ P := by
    have h1 := fr.cA.stage_le
    have h2 := Leaf_headrow.core_le_stage fr.cA
    have h3 := data.cut
    linarith
  -- the top is the pair (α, β) at lag zero
  have lowR : R0.a < R0.b.val + 1 := by
    rw [R0a, R0b]; have := xsj_lt fr.cA.core fr.cA.j; linarith
  have NPR : R0.N ≤ P := by
    have h1 := Leaf_rowcases.vN_le R0
    rw [hα] at h1
    have h2 := fr.cA.stage_le
    linarith [data.cut]
  obtain ⟨-, βα, hR0⟩ := proj_low data.ih R0.proj NPR lowR
  have R0Y : R0.Y = pairY (Splits.sj fr.cA.core fr.cA.j) (Splits.sj fr.cB.core fr.cB.j) := by
    show (R0.a + R0.N) / 2 = _
    rw [hR0, R0a, R0b]
  -- both runs are positive: `b ≤ a < β ≤ α`
  have jb : 0 < fr.cB.j := by
    rcases Nat.eq_zero_or_pos fr.cB.j with h | h
    · rw [h, Leaf_runarith.sj_zero] at crossB; linarith
    · exact h
  have ja : 0 < fr.cA.j := by
    rcases Nat.eq_zero_or_pos fr.cA.j with h | h
    · rw [R0a, R0b, h, Leaf_runarith.sj_zero] at βα; linarith
    · exact h
  refine ⟨ja, jb, ?_⟩
  have hA1 := runA_height fr ja
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have gL := cross_L_grid (a := fr.cA.core) (j := fr.cA.j) (c := Splits.sj fr.cB.core fr.cB.j)
    (g := M v n) (by omega) (by rw [← R0Y]; exact gR) 0 (Nat.zero_le _)
  -- U = (a, β) is a limit (limit mate a) strictly below the top
  have β1 := xsj_lt fr.cB.core fr.cB.j
  have legU : |Splits.sj fr.cB.core fr.cB.j - fr.cA.core| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have UP : (Splits.sj fr.cB.core fr.cB.j + fr.cA.core + 1) / 2 ≤ P := by linarith
  have lU := S3Core.limit_midpoint data.ih UP (InteriorPrefix.nil _) legU (fus_sj fb0 fr.cB.j)
    fr.cA.limit
  have eU : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) =
      (Splits.sj fr.cB.core fr.cB.j + fr.cA.core + 1) / 2 := by
    rw [Leaf_runarith.sj_zero]; unfold pairY; ring
  have fU : IsFusible (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) := by
    rw [eU]; exact lU.1
  have a1 := WalkAdapter.core_one fr.cA
  have βa : fr.cA.core ≤ Splits.sj fr.cB.core fr.cB.j := crossB.le
  have U1 : 1 ≤ pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) := by
    rw [eU]; linarith
  have Ult : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) < R0.Y := by
    rw [R0Y]
    have := sj_lt_sj fa0 ja
    unfold pairY
    linarith
  have Uv : pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j) ≤ v :=
    limit_le_v fv fU (by linarith) (by rw [eU]; exact lU.2.2) (by linarith)
  have rU : Reach v n (pairY (Splits.sj fr.cA.core 0) (Splits.sj fr.cB.core fr.cB.j)) (M v n) 0 :=
    reach_entry fv n fU U1 Uv gL le_rfl (Chain.nil _ _)
  obtain ⟨P1, hP1, c1, re1⟩ := cross_walk_gain (g := 1) data.ih fr.cA.limit fb0 a1 ba crossB aP
    (Or.inl rfl) rU
  rw [← hY] at re1
  exact ⟨P1, by omega, c1, re1⟩

/-- **Zero carry, top above v, crossing `a < β`: Reach + Rows**. Order 2 as in the
both-runs case of `rows_above_noncross`; order 1 by `cross_order1` as an `Entry1` with `i1 = 0`. -/
theorem rows_above_cross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e0 : e ≤ 0) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y)
    (cross : fr.cA.core < R0.b.val) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  classical
  have fv := data.fv
  have v1 : 1 ≤ v := by linarith [data.band]
  obtain ⟨hD, kM⟩ := zero_off_bottom data hk he e0
  obtain ⟨lag0, gR, zR⟩ := above_entry data hk fr he R0 R0a R0b hR
  rw [kM] at lag0 gR
  obtain ⟨ja, jb, P1, hP1, c1, re1⟩ := cross_order1 data hk fr he R0 R0a R0b hR cross
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.stage_le; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  -- order 2's frames (α, S^i b); the top is (α, β)
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have GR : G fr.cB.j = R0 :=
    vframe_eq (by rw [hGa _ le_rfl, R0a, fr.cA.run]) (by rw [hGb _ le_rfl, R0b])
  -- the foot (α, b) has the limit mate b, strictly below the top: at or below v
  have G0v : (G 0).Y ≤ v := by
    have lt := Y_lt_of_b (f := G fr.cB.j) (g := G 0)
      ((hGa 0 (Nat.zero_le _)).trans (hGa _ le_rfl).symm)
      (by rw [hGb 0 (Nat.zero_le _), hGb _ le_rfl]; exact sj_lt_sj fb0 jb)
    rw [GR] at lt
    have NP : (G 0).N ≤ P := by
      have := Leaf_rowcases.vN_le (G 0); rw [hGa 0 (Nat.zero_le _)] at this; linarith
    have ns := (S3Link.limit_midpoint data.ih (by rw [hGa 0 (Nat.zero_le _)]; exact fα)
      (G 0).proj NP (by rw [hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero]; exact fr.cB.limit)).2.2
    exact limit_le_v fv (G 0).fusY (by linarith [(G 0).one_lt]) ns (by linarith)
  obtain ⟨iB, hiB, hvB, abB⟩ := Leaves15.last_le (v := v) (Y := fun i => (G i).Y) fr.cB.j
    ⟨0, Nat.zero_le _, G0v⟩
  have hvB' : (G iB).Y ≤ v := hvB
  have iBlt : iB < fr.cB.j := by
    rcases hiB.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, GR] at hvB'
      exact absurd hvB' (not_le.mpr hR)
  have pre := above_prefix data fr (G := G) (A := fr.cA.stage) (j0 := fr.cB.j) (iB := iB) hGa hGb
    le_rfl fα αP (by rw [GR]; exact lag0) (by rw [GR]; exact gR) (by rw [GR]; exact zR) abB
  obtain ⟨s1, g1, z1⟩ := pre (iB + 1) (by omega) (by omega)
  obtain ⟨q, c, hq, hlag, re⟩ := entry_step data fr (G := G) (A := fr.cA.stage) (iB := iB)
    (fun i _ => hGa i (by omega)) (fun i _ => hGb i (by omega)) (by omega) fα αP
    (by rw [s1, GR]; exact lag0) g1 z1 (abB (iB + 1) (by omega) (by omega)) hvB'
  obtain ⟨K', d', qK, -, ch⟩ := chain_of_reach fv v1 (G iB).fusY (G iB).one_lt.le re
  -- order 1: the frame itself, reached through the corner U
  let e1 : Entry1 fr n :=
    { i1 := 0
      hi1 := Nat.zero_le _
      Hm := fun _ => toV fr
      hHa := fun _ _ => rfl
      hHb := fun i hi => by
        obtain rfl : i = 0 := by omega
        exact (Leaf_runarith.sj_zero _).symm
      P1 := P1
      hP1 := by omega
      leg1 := ⟨c1, re1⟩ }
  let o := ordersV_first2 data hk fr hGa hGb hiB ch (by omega) (by omega) e1
  have lag := ordersV_lag data hk fr o
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have i1 : o.i1 = 0 := rfl
  have p1 : o.P1 = P1 := rfl
  have iA : o.st.iA = fr.cA.j := rfl
  have iB' : o.st.iB = iB := rfl
  have c33 : Col33V fr n D e :=
    { o := o
      margin := Or.inl ⟨by omega, by omega⟩
      time := by
        unfold TimeV
        refine ⟨fun h => absurd hD (not_lt.mpr h), fun _ => ⟨fun _ => ?_, fun h1 => by omega⟩⟩
        have m1 := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
        omega }
  exact col33V_rows data hk fr c33

/-- **`CrossAbove` holds.** -/
theorem crossAbove : Leaves17.CrossAbove := by
  intro P v X V r n D l H data k hk fr e he _ e0 R0 R0a R0b hR cr
  exact rows_above_cross data hk fr he e0 R0 R0a R0b hR cr

/-- **`AboveZero` holds** (`aboveZero_of_cross` with `crossAbove`). -/
theorem aboveZero : Leaves17.AboveZero := Leaves17.aboveZero_of_cross crossAbove

end CrossSec

/-! ## 2. Carry one: the partition and the closed branch

`CarryOne` splits by the top `R0 = (α, β)` and the column. Proved here: off the bottom column (`D + 2 ≠ M`)
at `e = 1` the top lies at or below `Sv = v + g_v` (`star_eq`, `t₀ = 2m`), so strictly below `Z v`; then a top
with an empty run has a limit mate (a when `j_A = 0`, b when `j_B = 0`), is a limit, and so is at or below v
(table: "M−1, e=1, Y_* > v: impossible with 0 or 1 run"). Remaining, exactly: the top at or below v
(`CarryBelow`), the top above v with both runs positive off the bottom (`CarryAboveTwo`), and
the top above v in the bottom column (`CarryAboveBottom`, bottom rows). -/

/-- **Carry one, top at or below v**. -/
def CarryBelow : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e = 1 → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → R0.Y ≤ v →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

/-- **Carry one, top above v, off the bottom column, both runs positive** (`K ≥ M + 2`). -/
def CarryAboveTwo : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e = 1 → D + 2 ≠ M v n → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → v < R0.Y →
    0 < fr.cA.j → 0 < fr.cB.j →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

/-- **Carry one, top above v, bottom column** (`D + 2 = M`, bottom rows). -/
def CarryAboveBottom : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e = 1 → D + 2 = M v n → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → v < R0.Y →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

section CarrySec
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag Leaf_abovev Leaf_abovev2

/-- **At carry one off the bottom the top is at most `Sv`** (table, `k = M−1, e = 1`): `R0.Y ≤ Y_* ≤
(α + B)/2` and `2(v − (α+B)/2) = λ − 2m` with `λ ≥ 0`. -/
theorem top_le_Sv {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e1 : e = 1) (hb : D + 2 ≠ M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) : R0.Y ≤ v + gapOf v := by
  have st := Leaf_headwalk.star_eq data hk fr he fr.B
  have t := top_le_star data hk fr R0 R0a R0b
  have l0 := Leaf_headwalk.lam_nonneg fr
  have ee : (e : ℚ) = 1 := by rw [e1]; norm_num
  unfold t0 at st
  rw [if_neg hb, ee] at st
  have z : (2 : ℚ) * (1 - 1) * Integration.width v n = 0 := by ring
  linarith

/-- **At carry one off the bottom a top above v has both runs positive** (table): with `j_A = 0` the
top has the limit mate a (`mate_pos_le_v`), with `j_B = 0` the limit mate b (`limit_midpoint`); either way it
is a limit below `Z v`, so at or below v. -/
theorem runs_of_above1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e1 : e = 1) (hb : D + 2 ≠ M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y) :
    0 < fr.cA.j ∧ 0 < fr.cB.j := by
  have hS := top_le_Sv data hk fr he e1 hb R0 R0a R0b
  have g := gapOf_pos v
  have RZ : R0.Y < v + 2 * gapOf v := by linarith
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  constructor
  · rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja
    · exfalso
      have := mate_pos_le_v data fr R0 (by rw [R0a, ja, Leaf_runarith.sj_zero]) RZ
      linarith
    · exact ja
  · rcases Nat.eq_zero_or_pos fr.cB.j with jb | jb
    · exfalso
      have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.stage_le; linarith [data.cut]
      have NP : R0.N ≤ P := by
        have := Leaf_rowcases.vN_le R0; rw [hα] at this; linarith
      have ns := (S3Link.limit_midpoint data.ih (by rw [hα]; exact fr.cA.lag.1) R0.proj NP
        (by rw [R0b, jb, Leaf_runarith.sj_zero]; exact fr.cB.limit)).2.2
      have := limit_le_v data.fv R0.fusY (by linarith [R0.one_lt]) ns RZ
      linarith
    · exact jb

/-! ### The bottom column above v (bottom rows)

In the bottom column `k + 2 = M`, so the top's lag bound `s(α, β) + m_B ≤ k + 1` (`above_entry`) leaves one
unit: order 2's precision less current lag stays at least `M − s₀ ≥ m_B + 1`, through a fixed step and
through a lag rise (`2M + 2 ≤ q + t` and `t' ≤ h(c) ≤ M − 1`). Every clock is at most `k + 1 = M − 1`,
so order 1's floor `M` leaves one unit on A's side as well. The level row at `e = 1` follows with at most one
loss on an eligible core, and the time row at the bottom asks only `k + 1 + h₀ ≤ F`. -/

/-- **A lag rise from above v keeps the new lag below M** (`t' ≤ h(c) ≤ h(W) − 1 ≤ M − 1`). -/
theorem rise_lag_le {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    {f g : VFrame} (ha : g.a = f.a) (fa : IsFusible f.a) (aP : f.a + 1 ≤ P)
    (hv : v < f.Y) (fZ : f.Y ≤ v + 2 * gapOf v) (gW : EnxLimit.Grid f.Y (M v n)) :
    g.s + 1 ≤ M v n := by
  have v0 : 0 < v := by linarith [data.band]
  have hWM : hmax ((f.a + f.N) / 2) ≤ M v n :=
    Leaf_abovev2.window_hmax data.fv v0 f.fusY hv fZ gW (by unfold M; omega)
  have pr₁ : S3Project.Projection g.b f.a g.s g.N := by rw [← ha]; exact g.proj
  have hαW : hmax f.a + 1 ≤ hmax ((f.a + f.N) / 2) := f.proj.2.2.2.2.2.2.1
  have sα := Leaf_smalledge.lag_le_height data.ih fa (by linarith) pr₁.1
  omega

/-- **`entry_step` with one unit of lag slack**: if the last position above v has
`t + m_B + 1 ≤ M`, the first retained position is reached at `q` with `t' + m_B + 1 ≤ q`. -/
theorem entry_step1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {iB : ℕ}
    (hGa : ∀ i ≤ iB + 1, (G i).a = A) (hGb : ∀ i ≤ iB + 1, (G i).b.val = Splits.sj fr.cB.core i)
    (hj : iB + 1 ≤ fr.cB.j) (fA : IsFusible A) (AP : A + 1 ≤ P)
    (lag1 : (G (iB + 1)).s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ M v n)
    (g1 : EnxLimit.Grid (G (iB + 1)).Y (M v n)) (z1 : (G (iB + 1)).Y ≤ v + 2 * gapOf v)
    (v1 : v < (G (iB + 1)).Y) (hv : (G iB).Y ≤ v) :
    ∃ q c, M v n ≤ q ∧ (G iB).s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ q ∧
      Reach v n (G iB).Y q c := by
  have mB0 := (stage_grid fr.cB).2
  have v0 : 0 < v := by linarith [data.band]
  have hM : hmax v + 1 ≤ M v n := by unfold M; omega
  have fb : IsFusible fr.cB.core := fr.cB.limit.1
  have ha : (G iB).a = (G (iB + 1)).a := (hGa iB (by omega)).trans (hGa (iB + 1) le_rfl).symm
  have fa1 : IsFusible (G (iB + 1)).a := by rw [hGa (iB + 1) le_rfl]; exact fA
  have aP1 : (G (iB + 1)).a + 1 ≤ P := by rw [hGa (iB + 1) le_rfl]; exact AP
  have mono := run_mono fr (j := iB + 1) hGa hGb (Nat.lt_succ_self iB)
  rcases mono.lt_or_eq with lt | hs
  · have gb : EnxLimit.Grid (G iB).b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by
      rw [hGb iB (by omega)]; exact runB_grid fr (by omega)
    obtain ⟨q, c, re, h1, -⟩ := rise_step data ha fa1 aP1 lt v1 z1 g1 gb (by omega)
    have sl := rise_lag_le data ha fa1 aP1 v1 z1 g1
    exact ⟨q, c, by omega, by omega, re⟩
  · have hb : hmax (G iB).b.val ≤ hmax (G (iB + 1)).b.val := by
      rw [hGb iB (by omega), hGb (iB + 1) le_rfl, hmax_sj fb, hmax_sj fb]; omega
    have gz := smaller_target_grid (G (iB + 1)) (G iB) fa1 ha hs.symm hb
    have hh := window_hmax data.fv v0 (G (iB + 1)).fusY v1 z1 g1 hM
    exact ⟨M v n, 0, le_rfl, by omega, Leaf_abovev.entry_reach data.fv (G iB) hv (gUp gz hh) le_rfl⟩

/-- **Order 2's foot keeps the slack** (`ps_lag` at `m_B + 1`, `foot_lag`). -/
theorem ordersV_lag1 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (o : OrdersV fr n)
    (top : (o.st.G o.st.iB).s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.st.q1)
    (hS : ∀ i < o.st.iB, ¬ OneS fr o.st.G i →
      (o.st.G i).s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.st.rS i) :
    fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.st.ps 0 := by
  have pl := ps_lag o.st (mB := S3Core.clock k fr.cB.p fr.cB.i + 1) (by omega)
    (fun i hi h => by have := hS i hi h; omega)
  have foot := foot_lag data hk fr (o.st.hGa 0 (Nat.zero_le _)) (o.st.hGb 0 (Nat.zero_le _))
  rw [foot] at pl
  omega

/-- **Carry one, bottom column, top above v: Reach + Rows** (bottom rows). -/
theorem rows_above_bottom {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e1 : e = 1) (hb : D + 2 = M v n) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  classical
  have fv := data.fv
  have v0 : 0 < v := by linarith [data.band]
  have v1 : 1 ≤ v := by linarith [data.band]
  have hM : hmax v + 1 ≤ M v n := by unfold M; omega
  have kM2 : k + 2 = M v n := by
    rcases Leaf_headlevel.column data hk he with ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd hb h
  have hD : D ≤ hmax v + n := by unfold M at hb; omega
  obtain ⟨lag0, gR0, zR⟩ := above_entry data hk fr he R0 R0a R0b hR
  have gR : EnxLimit.Grid R0.Y (M v n) := gUp gR0 (by omega)
  have lagM : R0.s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n := by omega
  have cA := Leaf_rowcases.clock_le k fr.cA.p fr.cA.i
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.stage_le; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have R0fa : IsFusible R0.a := by rw [hα]; exact fα
  have NP0 : R0.N ≤ P := by have := Leaf_rowcases.vN_le R0; rw [hα] at this; linarith
  have noR2 : ¬ HasLeftRank 2 R0.Y := fun r2 => Leaves15.no_rank_two_run fv hR zR r2
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have GR : G fr.cB.j = R0 :=
    vframe_eq (by rw [hGa _ le_rfl, R0a, fr.cA.run]) (by rw [hGb _ le_rfl, R0b])
  have limb : ∀ f : VFrame, f.b.val = fr.cB.core → IsFusible f.a → f.a + 1 ≤ P → ¬ IsSucc f.Y :=
    fun f hb fa hP => by
      have NP : f.N ≤ P := by have := Leaf_rowcases.vN_le f; linarith
      exact (S3Link.limit_midpoint data.ih fa f.proj NP (by rw [hb]; exact fr.cB.limit)).2.2
  -- order 2 on both runs: the foot (α, b) is at or below v; enter at the last position at or below v
  have both2 : 0 < fr.cB.j → ∃ iB, iB < fr.cB.j ∧ ∃ p0 d0, ∃ ch : Chain v (M v n) (G iB).Y p0 d0,
      M v n ≤ p0 ∧ (G iB).s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ p0 := fun jb => by
    have G0v : (G 0).Y ≤ v := by
      have lt := Y_lt_of_b (f := G fr.cB.j) (g := G 0)
        ((hGa 0 (Nat.zero_le _)).trans (hGa _ le_rfl).symm)
        (by rw [hGb 0 (Nat.zero_le _), hGb _ le_rfl]; exact sj_lt_sj fb0 jb)
      rw [GR] at lt
      exact limit_le_v fv (G 0).fusY (by linarith [(G 0).one_lt])
        (limb (G 0) (by rw [hGb 0 (Nat.zero_le _), Leaf_runarith.sj_zero])
          (by rw [hGa 0 (Nat.zero_le _)]; exact fα) (by rw [hGa 0 (Nat.zero_le _)]; exact αP))
        (by linarith)
    obtain ⟨iB, hiB, hvB, abB⟩ := Leaves15.last_le (v := v) (Y := fun i => (G i).Y) fr.cB.j
      ⟨0, Nat.zero_le _, G0v⟩
    have hvB' : (G iB).Y ≤ v := hvB
    have iBlt : iB < fr.cB.j := by
      rcases hiB.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [h, GR] at hvB'
        exact absurd hvB' (not_le.mpr hR)
    have pre := above_prefix data fr (G := G) (A := fr.cA.stage) (j0 := fr.cB.j) (iB := iB) hGa hGb
      le_rfl fα αP (by rw [GR]; exact lagM) (by rw [GR]; exact gR) (by rw [GR]; exact zR) abB
    obtain ⟨s1, g1, z1⟩ := pre (iB + 1) (by omega) (by omega)
    obtain ⟨q, c, hq, hlag, re⟩ := entry_step1 data fr (G := G) (A := fr.cA.stage) (iB := iB)
      (fun i _ => hGa i (by omega)) (fun i _ => hGb i (by omega)) (by omega) fα αP
      (by rw [s1, GR]; omega) g1 z1 (abB (iB + 1) (by omega) (by omega)) hvB'
    obtain ⟨K', d', qK, -, ch⟩ := chain_of_reach fv v1 (G iB).fusY (G iB).one_lt.le re
    exact ⟨iB, iBlt, K', d', ch, by omega, by omega⟩
  -- the slack of order 2 entered on its first run (`ordersV_first2`)
  have lag2 : ∀ {iB p0 d0 : ℕ} (hiB : iB ≤ fr.cB.j) (ch : Chain v (M v n) (G iB).Y p0 d0)
      (hp0 : M v n ≤ p0) (el : (G iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ p0)
      (el1 : (G iB).s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ p0) (e1' : Entry1 fr n),
      fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤
        (ordersV_first2 data hk fr hGa hGb hiB ch hp0 el e1').st.ps 0 :=
    fun {iB p0 d0} hiB ch hp0 el el1 e1' =>
      ordersV_lag1 data hk fr (ordersV_first2 data hk fr hGa hGb hiB ch hp0 el e1') el1
        (fun i hi _ => by
          have h := srun_lag fr (G := G) (A := fr.cA.stage) (j := iB)
            (mB := S3Core.clock k fr.cB.p fr.cB.i + 1) (q := p0)
            (fun t ht => hGa t (ht.trans hiB)) (fun t ht => hGb t (ht.trans hiB)) (by omega) i hi.le
          rw [← Nat.add_assoc] at h
          exact h)
  by_cases cr : fr.cA.core < R0.b.val
  · -- the crossing: order 1 through the corner U (`cross_order1`)
    obtain ⟨ja, jb, P1, hP1, c1, re1⟩ := cross_order1 data hk fr he R0 R0a R0b hR cr
    obtain ⟨iB, iBlt, p0, d0, ch, hp0, el1⟩ := both2 jb
    let e1' : Entry1 fr n :=
      { i1 := 0
        hi1 := Nat.zero_le _
        Hm := fun _ => toV fr
        hHa := fun _ _ => rfl
        hHb := fun i hi => by
          obtain rfl : i = 0 := by omega
          exact (Leaf_runarith.sj_zero _).symm
        P1 := P1
        hP1 := by omega
        leg1 := ⟨c1, re1⟩ }
    let o := ordersV_first2 data hk fr hGa hGb iBlt.le ch hp0 (by omega) e1'
    have l1 : fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.st.ps 0 :=
      lag2 iBlt.le ch hp0 (by omega) el1 e1'
    have i1 : o.i1 = 0 := rfl
    have p1 : o.P1 = P1 := rfl
    have iA : o.st.iA = fr.cA.j := rfl
    have iB' : o.st.iB = iB := rfl
    have c33 : Col33V fr n D e :=
      { o := o
        margin := Or.inl ⟨by subst e1; omega, by subst e1; omega⟩
        time := by
          unfold TimeV
          refine ⟨fun _ => ?_, fun h => absurd hD (not_le.mpr h)⟩
          have m1 := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
          omega }
    exact col33V_rows data hk fr c33
  have hc : R0.b.val ≤ fr.cA.core := not_lt.mp cr
  obtain ⟨L, hL⟩ := beta_frames data fr R0 R0a hc
  have hLa : ∀ i ≤ fr.cA.j, (L i).a = Splits.sj fr.cA.core i := fun i hi => (hL i hi).1
  have hLb : ∀ i ≤ fr.cA.j, (L i).b = R0.b := fun i hi => (hL i hi).2.1
  have hLN : ∀ i ≤ fr.cA.j, (L i).N = R0.N := fun i hi => (hL i hi).2.2
  have crossB : Splits.sj fr.cB.core fr.cB.j ≤ fr.cA.core := by rw [← R0b]; exact hc
  obtain ⟨Hm, Hm0, hm⟩ := mate_frames data hk fr le_rfl crossB
  have hHa : ∀ i ≤ fr.cB.j, (Hm i).a = fr.cA.core := fun i hi => (hm i hi).1
  have hHb : ∀ i ≤ fr.cB.j, (Hm i).b.val = Splits.sj fr.cB.core i := fun i hi => (hm i hi).2
  have L0e : L 0 = Hm fr.cB.j :=
    vframe_eq (by rw [hLa 0 (Nat.zero_le _), hHa _ le_rfl, Leaf_runarith.sj_zero])
      (by rw [hLb 0 (Nat.zero_le _), hHb _ le_rfl, R0b])
  have L0 : (L 0).Y = (Hm fr.cB.j).Y := by rw [L0e]
  have LY : ∀ t ≤ fr.cA.j, (L t).Y = (Splits.sj fr.cA.core t + R0.N) / 2 := fun t ht => by
    show ((L t).a + (L t).N) / 2 = _
    rw [hLa t ht, hLN t ht]
  have LtopY : (L fr.cA.j).Y = R0.Y := by
    rw [LY _ le_rfl]
    show _ = (R0.a + R0.N) / 2
    rw [R0a]
  rcases Nat.eq_zero_or_pos fr.cA.j with ja | ja <;>
    rcases Nat.eq_zero_or_pos fr.cB.j with jb | jb
  · -- no runs: the top is the frame, at or below v
    exfalso
    have eR : R0 = toV fr := vframe_eq (by rw [R0a, ja, Leaf_runarith.sj_zero]; rfl)
      (by rw [R0b, jb, Leaf_runarith.sj_zero]; rfl)
    have h1 := Leaves15.frame_le_v data hk fr he
    have h2 : (toV fr).Y = fr.Y := toV_Y fr
    rw [eR] at hR
    linarith
  · -- only B: α = a; one order-1 unit lost on the eligible a
    have αa : fr.cA.stage = fr.cA.core := Leaf_unit1geo.stage_core_of_j0 fr ja
    have elA : S3Core.Eligible fr.cA.core := (S3Core.eligible_iff fr.cA.limit).mpr fun ra =>
      noR2 (S3Link.midpoint_rank_two data.ih R0fa R0.proj NP0
        (Or.inr (Or.inl (by rw [hα, αa]; exact ra))))
    have hjB : fr.cB.j - 1 + 1 = fr.cB.j := by omega
    have Gv : (G (fr.cB.j - 1)).Y ≤ v := by
      have lt := Y_lt_of_b (f := G fr.cB.j) (g := G (fr.cB.j - 1))
        ((hGa _ (by omega)).trans (hGa _ le_rfl).symm)
        (by rw [hGb _ (by omega), hGb _ le_rfl]; exact sj_lt_sj fb0 (by omega))
      rw [GR] at lt
      exact mate_pos_le_v data fr (G (fr.cB.j - 1)) (by rw [hGa _ (by omega), αa]) (by linarith)
    obtain ⟨q, c, hq, hlag, re⟩ := entry_step1 data fr (G := G) (A := fr.cA.stage)
      (iB := fr.cB.j - 1) (fun i _ => hGa i (by omega)) (fun i _ => hGb i (by omega)) (by omega)
      fα αP (by rw [hjB, GR]; omega) (by rw [hjB, GR]; exact gR) (by rw [hjB, GR]; exact zR)
      (by rw [hjB, GR]; exact hR) Gv
    obtain ⟨K', d', qK, -, ch⟩ := chain_of_reach fv v1 (G (fr.cB.j - 1)).fusY
      (G (fr.cB.j - 1)).one_lt.le re
    let e1' : Entry1 fr n :=
      { i1 := fr.cB.j - 1
        hi1 := by omega
        Hm := G
        hHa := fun i hi => (hGa i (by omega)).trans αa
        hHb := fun i hi => hGb i (by omega)
        P1 := q
        hP1 := hq
        leg1 := ⟨c, re⟩ }
    let o := ordersV_first2 data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch (by omega)
      (by omega) e1'
    have l1 : fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.st.ps 0 :=
      lag2 (iB := fr.cB.j - 1) (by omega) ch (by omega) (by omega) (by omega) e1'
    have i1 : o.i1 = fr.cB.j - 1 := rfl
    have p1 : o.P1 = q := rfl
    have iA : o.st.iA = fr.cA.j := rfl
    have iB' : o.st.iB = fr.cB.j - 1 := rfl
    have c33 : Col33V fr n D e :=
      { o := o
        margin := Or.inr (Or.inl ⟨by subst e1; omega, by subst e1; omega, elA⟩)
        time := by
          unfold TimeV
          refine ⟨fun _ => ?_, fun h => absurd hD (not_le.mpr h)⟩
          have m1 := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
          omega }
    exact col33V_rows data hk fr c33
  · -- only A: β = b; one order-2 unit lost on the eligible b
    have R0bb : R0.b.val = fr.cB.core := by rw [R0b, jb, Leaf_runarith.sj_zero]
    have elB : S3Core.Eligible fr.cB.core := (S3Core.eligible_iff fr.cB.limit).mpr fun rb =>
      noR2 (S3Link.midpoint_rank_two data.ih R0fa R0.proj NP0
        (Or.inr (Or.inr (by rw [R0bb]; exact rb))))
    have hiA : fr.cA.j - 1 ≤ fr.cA.j := Nat.sub_le _ _
    have aP : ∀ t ≤ fr.cA.j, Splits.sj fr.cA.core t + 1 ≤ P := fun t ht => by
      have := sj_le_sj fr.cA.core ht
      rw [fr.cA.run] at this
      linarith
    have Lv : (L (fr.cA.j - 1)).Y ≤ v := by
      have lt : (L (fr.cA.j - 1)).Y < (L fr.cA.j).Y := by
        rw [LY _ hiA, LY _ le_rfl]
        have := sj_lt_sj fa0 (show fr.cA.j - 1 < fr.cA.j by omega)
        linarith
      rw [LtopY] at lt
      exact limit_le_v fv (L _).fusY (by linarith [(L (fr.cA.j - 1)).one_lt])
        (limb (L _) (by rw [hLb _ hiA]; exact R0bb) (by rw [hLa _ hiA]; exact fus_sj fa0 _)
          (by rw [hLa _ hiA]; exact aP _ hiA)) (by linarith)
    have abL : ∀ t, fr.cA.j - 1 < t → t ≤ fr.cA.j → v < (L t).Y := fun t h1 h2 => by
      have : t = fr.cA.j := by omega
      rw [this, LtopY]
      exact hR
    have gL := (large_grid fr hLa hLN fv v0 hM (by rw [LtopY]; exact gR) (by rw [LtopY]; exact zR)
      (fr.cA.j - 1) hiA abL).1
    let e1' := entry1_first fv fr hLa hLb hLN hiA Lv gL hHa hHb L0
    have G0R : G 0 = R0 := by rw [← GR, jb]
    have aboveB : ∀ t ≤ fr.cB.j, v < (G t).Y := fun t ht => by
      have : t = 0 := by omega
      rw [this, G0R]
      exact hR
    obtain ⟨F, -, hF⟩ := larger_frames data hk fr
    have FY : ∀ t ≤ fr.cA.j, (F t).Y = yA fr t := fun t ht => by
      obtain ⟨Fa, -, FN⟩ := hF t ht
      unfold VFrame.Y yA
      rw [Fa, FN]
    have yAtop : yA fr fr.cA.j = R0.Y := by
      rw [← stage_Y data hk fr hGa hGb, G0R]
    have hvA : yA fr (fr.cA.j - 1) ≤ v := by
      obtain ⟨Fa, Fb, -⟩ := hF _ hiA
      have lt : yA fr (fr.cA.j - 1) < yA fr fr.cA.j := by
        unfold yA
        have := sj_lt_sj fa0 (show fr.cA.j - 1 < fr.cA.j by omega)
        linarith
      rw [yAtop] at lt
      rw [← FY _ hiA] at lt ⊢
      exact limit_le_v fv (F _).fusY (by linarith [(F (fr.cA.j - 1)).one_lt])
        (limb (F _) (by rw [Fb]; rfl) (by rw [Fa]; exact fus_sj fa0 _) (by rw [Fa]; exact aP _ hiA))
        (by linarith)
    have abA : ∀ t, fr.cA.j - 1 < t → t ≤ fr.cA.j → v < yA fr t := fun t h1 h2 => by
      have : t = fr.cA.j := by omega
      rw [this, yAtop]
      exact hR
    let e2 := entry2_large data hk fr hGa hGb (fun i hi _ => absurd hi (by omega))
      (by rw [GR]; exact gR) (by rw [GR]; exact zR) aboveB hiA abA hvA
    have el2 : (e2.G e2.iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n := by
      show (G 0).s + _ ≤ _
      rw [G0R]
      exact lagM
    let o := ordersV_of_entries data hk fr e2 el2 e1'
    have l1 : fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.st.ps 0 :=
      ordersV_lag1 data hk fr o (by show (G 0).s + _ + 1 ≤ M v n; rw [G0R]; omega)
        (fun i hi _ => absurd hi (Nat.not_lt_zero i))
    have hP := o.hP1
    have i1 : o.i1 = fr.cB.j := rfl
    have iA : o.st.iA = fr.cA.j - 1 := rfl
    have iB' : o.st.iB = 0 := rfl
    have c33 : Col33V fr n D e :=
      { o := o
        margin := Or.inr (Or.inr ⟨by subst e1; omega, by subst e1; omega, elB⟩)
        time := by
          unfold TimeV
          refine ⟨fun _ => ?_, fun h => absurd hD (not_le.mpr h)⟩
          have m1 := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
          omega }
    exact col33V_rows data hk fr c33
  · -- both runs: both orders enter on their first runs, nothing is lost
    obtain ⟨iB, iBlt, p0, d0, ch, hp0, el1⟩ := both2 jb
    have L0v : (L 0).Y ≤ v := by
      have lt : (L 0).Y < (L fr.cA.j).Y := by
        rw [LY 0 (Nat.zero_le _), LY _ le_rfl]
        have := sj_lt_sj fa0 ja
        linarith
      rw [LtopY] at lt
      exact mate_pos_le_v data fr (L 0) (by rw [hLa 0 (Nat.zero_le _), Leaf_runarith.sj_zero])
        (by linarith)
    obtain ⟨i0, hi0, hv0, ab0⟩ := first_le (Y := fun i => (L i).Y) fr.cA.j L0v
    have gL := (large_grid fr hLa hLN fv v0 hM (by rw [LtopY]; exact gR)
      (by rw [LtopY]; exact zR) i0 hi0 ab0).1
    let e1' := entry1_first fv fr hLa hLb hLN hi0 hv0 gL hHa hHb L0
    let o := ordersV_first2 data hk fr hGa hGb iBlt.le ch hp0 (by omega) e1'
    have l1 : fr.s + S3Core.clock k fr.cB.p fr.cB.i + 1 ≤ o.st.ps 0 :=
      lag2 iBlt.le ch hp0 (by omega) el1 e1'
    have hP := o.hP1
    have i1 : o.i1 = fr.cB.j := rfl
    have iA : o.st.iA = fr.cA.j := rfl
    have iB' : o.st.iB = iB := rfl
    have c33 : Col33V fr n D e :=
      { o := o
        margin := Or.inl ⟨by subst e1; omega, by subst e1; omega⟩
        time := by
          unfold TimeV
          refine ⟨fun _ => ?_, fun h => absurd hD (not_le.mpr h)⟩
          have m1 := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
          omega }
    exact col33V_rows data hk fr c33

/-- **`CarryAboveBottom` holds.** -/
theorem carryAboveBottom : CarryAboveBottom := by
  intro P v X V r n D l H data k hk fr e he _ e1 hb R0 R0a R0b hR
  exact rows_above_bottom data hk fr he e1 hb R0 R0a R0b hR

/-- **`CarryOne` from its two remaining branches** (the partition is exhaustive: top at or below v; above v
in the bottom column, `carryAboveBottom`; above v off the bottom, where `runs_of_above1` forces both runs). -/
theorem carryOne_of_parts (h1 : CarryBelow) (h2 : CarryAboveTwo) :
    Leaves17.CarryOne := by
  intro P v X V r n D l H data k hk fr e he hY e1
  obtain ⟨R0, R0a, R0b⟩ := top_frame data hk fr
  by_cases hv : R0.Y ≤ v
  · exact h1 data hk fr e he hY e1 R0 R0a R0b hv
  have hR : v < R0.Y := not_le.mp hv
  by_cases hb : D + 2 = M v n
  · exact carryAboveBottom data hk fr e he hY e1 hb R0 R0a R0b hR
  obtain ⟨ja, jb⟩ := runs_of_above1 data hk fr he e1 hb R0 R0a R0b hR
  exact h2 data hk fr e he hY e1 hb R0 R0a R0b hR ja jb

end CarrySec

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves18

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.runA_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.cross_L_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.cross_order1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.rows_above_cross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.crossAbove
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.aboveZero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.top_le_Sv
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.runs_of_above1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.rise_lag_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.entry_step1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.ordersV_lag1
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.rows_above_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.carryAboveBottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves18.carryOne_of_parts

-- discharging Leaves16.TraceRowsRest.
-- Downstream of Leaves16.
module

public import Fusible.Leaves16

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaves17
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
open Leaf_unit1t Leaf_resetreach Leaves15 Leaves16
noncomputable section

/-! ## 1. The two branches of `TraceRowsRest`

`carry01` splits the carry. At `e ≤ 0` the negated `LowCase` says every top `R0 = (α, β)` (one exists by
`Leaf_entry.top_frame`) lies strictly above v. At `e = 1` nothing more is known. -/

/-- **The zero-carry branch** (at `e ≤ 0`): every top `(α, β)` lies above v. -/
def AboveZero : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e ≤ 0 →
    (∀ R0 : VFrame, R0.a = Splits.sj fr.cA.core fr.cA.j →
      R0.b.val = Splits.sj fr.cB.core fr.cB.j → v < R0.Y) →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

/-- **The carry-one branch** (at `e = 1`, bottom and `k = M − 1`). -/
def CarryOne : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e = 1 →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

/-- **`TraceRowsRest` is exactly the two branches.** -/
theorem rest_of_branches (h0 : AboveZero) (h1 : CarryOne) : TraceRowsRest := by
  intro P v X V r n D l H data k hk fr e he hY nlc
  rcases Leaf_unit1geo.carry01 data hk he with e0 | e1
  · refine h0 data hk fr e he hY e0 (fun R0 R0a R0b => ?_)
    by_contra hle
    exact nlc ⟨e0, R0, R0a, R0b, not_lt.mp hle⟩
  · exact h1 data hk fr e he hY e1

/-! ## 2. Above v at zero carry the lowering keeps its lag

Leaves16's `top_lt_Z`, `align_above` and `rise_above` assumed the lowered top at or below v. Here the
same arguments run with that assumption replaced by what they actually use: `Y_* < Z v`, which holds as
soon as the lowering is strict (`star_lt_Z`: at `Y_* = Z v` both displacements vanish and γ = β). A
lag rise forces a strict lowering (`strict_of_rise`), so the rise is the first case and lands at or
below v. Hence when every top is above v the lowering keeps the lag `s₀ = s(α, β)` and the top is on grid
`k + 1` (`above_entry`). -/

section AboveEntry
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag

/-- **A strict lowering has its entry top strictly below `Z v`** (`top_lt_Z`'s argument). -/
theorem star_lt_Z {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ)
    (βγ : fr.cB.stage ≤ γ.val) (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (ne : fr.cB.stage ≠ γ.val) :
    (fr.cA.stage + Zw) / 2 < v + 2 * gapOf v := by
  have m0 := gapOf_pos v
  have e01 : e = 0 ∨ e = 1 := by
    rcases Leaf_headlevel.column data hk he with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inr h
    · exact h
  have wd : Integration.width v n ≤ gapOf v :=
    div_le_self m0.le (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
  have w₀ : 0 ≤ Integration.width v n := div_nonneg m0.le (by positivity)
  have t4 : t0 v n D (e : ℚ) ≤ 4 * gapOf v := by
    unfold t0
    split_ifs
    · exact le_rfl
    · rcases e01 with h | h <;> rw [h] <;> push_cast <;> nlinarith
  have st := star_eq data hk fr he Zw
  have l0 := lam_nonneg fr
  have YZ : (fr.cA.stage + Zw) / 2 ≤ v + 2 * gapOf v := by linarith
  rcases YZ.lt_or_eq with lt | eqZ
  · exact lt
  exfalso
  have ρ0 : Zw = fr.B := by linarith
  have fβ : IsFusible fr.cB.stage := by rw [← fr.cB.run]; exact fus_sj fr.cB.limit.1 _
  have β1 : 1 ≤ fr.cB.stage := by
    have := S3Core.sj_ge fr.cB.core fr.cB.j
    rw [fr.cB.run] at this
    linarith [WalkAdapter.core_one fr.cB]
  apply ne
  by_contra ne'
  have lt : fr.cB.stage < γ.val := lt_of_le_of_ne βγ ne'
  have ex := (fr.cB.exact_stage ⟨fr.cB.stage, fβ, β1⟩).mpr rfl
  have Sγ : fr.cB.stage + gapOf fr.cB.stage ≤ γ.val := by
    by_contra h
    exact absurd (Leaf_abovev2.below_succ fβ γ.2.1 (not_le.mp h)) (not_le.mpr lt)
  have wγ : OrderedOmegaDerivative γ fr.B := by rw [← ρ0]; exact pr0.2.1.2.1
  exact ex.2 (wγ.mono Sγ)

/-- **A lag rise from the entry forces a strict lowering**: at γ = β the entry frame is `(α, β)` itself,
whose lag is `s(α, β)` (`Lag.unique`). -/
theorem strict_of_rise (fr : Frame P v X V H k) (R0 : VFrame)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ) (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw)
    (lt : s0 < R0.s) : fr.cB.stage ≠ γ.val := by
  intro h
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
  have bEq : R0.b = γ := Subtype.ext (hβ.trans h)
  have l1 := R0.proj.1
  rw [bEq, hα] at l1
  have := S3Project.Lag.unique l1 pr0.1
  omega

/-- **`align_above` from `Y_* < Z v`**: its proof uses the lowered top only through `top_lt_Z`. -/
theorem align_of_lt {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ)
    (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (hY : v < (fr.cA.stage + Zw) / 2) (tZ : (fr.cA.stage + Zw) / 2 < v + 2 * gapOf v) :
    EnxLimit.Grid (T^[s0] fr.cA.stage) (k - s0) := by
  obtain ⟨-, -, Av, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have ZP : Zw ≤ P := ZB.trans (Bv.trans data.cut)
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have α1 : 1 ≤ fr.cA.stage := by
    have := S3Core.sj_ge fr.cA.core fr.cA.j
    rw [fr.cA.run] at this
    linarith [WalkAdapter.core_one fr.cA]
  have sα : IsSucc fr.cA.stage := by
    by_contra ns
    have la : Limit fr.cA.stage := ⟨fα, by linarith, ns⟩
    have r1 := S3Link.midpoint_rank (m := 1) (k := 0) data.ih fα pr0 ZP
      (Limit.hasLeftRank (S3Link.limit_descent data.ih fα pr0 ZP la)) γ.2.1
    have lY : Limit ((fr.cA.stage + Zw) / 2) := S3Core.limit_of_rank_one r1
    exact absurd (Leaf_abovev2.limit_le_v data.fv lY.1 lY.2.1 lY.2.2 tZ) (not_le.mpr hY)
  obtain ⟨gα0, -⟩ := stage_grid fr.cA
  have gαk : EnxLimit.Grid fr.cA.stage k := gUp gα0 (by unfold S3Core.clock; split_ifs <;> omega)
  have hαk : hmax fr.cA.stage ≤ k := by
    obtain ⟨p, fp, ep⟩ := sα
    by_contra h
    have c := succ_choice fp k (by rw [← ep]; omega)
    rw [← ep] at c
    exact c gαk
  obtain ⟨fx, -, hh⟩ := Leaf_smalledge.iterate_height data.ih fα (by linarith) s0
    (fun i hi => by linarith [pr0.1.2 i hi, γ.2.2])
  exact Splits.gridF fx (by omega)

/-- **`rise_above` from `Y_* < Z v`** (first case): its proof uses the lowered top's position only
through `top_lt_Z`. The conclusion is a reach of the lowered top, so it lies at or below v. -/
theorem rise_above_of {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (γ : OmegaBase) (Zw : ℚ) (s0 : ℕ)
    (pr0 : S3Project.Projection γ fr.cA.stage s0 Zw) (ZB : Zw ≤ fr.B)
    (sm : s0 + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1)
    (gW : EnxLimit.Grid ((fr.cA.stage + Zw) / 2) (k + 1))
    (hY : v < (fr.cA.stage + Zw) / 2) (tZ : (fr.cA.stage + Zw) / 2 < v + 2 * gapOf v)
    (lt : s0 < R0.s) :
    ∃ q c, Reach v n R0.Y q c ∧ 2 * M v n + 2 ≤ q + s0 ∧
      R0.s + S3Core.clock k fr.cB.p fr.cB.i ≤ q := by
  have kM : k + 1 ≤ M v n := by rw [hk]; unfold k0 M; omega
  have hMd : M v n = hmax v + 1 + n := rfl
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  obtain ⟨-, -, Av, Bv⟩ := Leaf_headrow.frame_le data hk fr
  have ZP : Zw ≤ P := ZB.trans (Bv.trans data.cut)
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have v0 : 0 < v := by linarith [data.band]
  have fW : IsFusible ((fr.cA.stage + Zw) / 2) := pr0.2.2.2.2.2.1
  have hWM : hmax ((fr.cA.stage + Zw) / 2) ≤ M v n :=
    Leaf_abovev2.window_hmax data.fv v0 fW hY tZ.le (gUp gW kM) (by omega)
  have pr₁ : S3Project.Projection R0.b fr.cA.stage R0.s R0.N := by rw [← hα]; exact R0.proj
  obtain ⟨E, bp, xE, EY, gEx, gap⟩ := next_edge_gap_strong data.ih fα pr0 ZP αP pr₁ lt
  have Lm := S3Link.markLift data.ih fα pr0 ZP
  have top := Lm.top
  have deep := Lm.deep
  have gE : EnxLimit.Grid E (M v n - s0) := gUp gEx (by omega)
  obtain ⟨lL, gL, price⟩ := Lm.bottom bp xE EY (by omega) gE
  rw [show M v n - s0 + s0 = M v n by omega] at gL price
  have LW := S3Amplify.up_le (s := s0) (Y := (fr.cA.stage + Zw) / 2) EY
  have Lv := Leaf_abovev2.limit_le_v data.fv lL.1 lL.2.1 lL.2.2 (lt_of_le_of_lt LW tZ)
  obtain ⟨gb, -⟩ := stage_grid fr.cB
  have gb' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by
    rw [R0b.trans fr.cB.run]; exact gb
  have gy := Leaf_smalledge.new_mid_grid data.ih fα (by linarith) pr₁ gb'
  have hαW : hmax fr.cA.stage + 1 ≤ hmax ((fr.cA.stage + Zw) / 2) := pr0.2.2.2.2.2.2.1
  have sα := Leaf_smalledge.lag_le_height data.ih fα (by linarith) pr₁.1
  have cB := Leaf_rowcases.clock_le k fr.cB.p fr.cB.i
  have fit : max (hmax fr.cA.stage + 1) (R0.s + 1 + (S3Core.clock k fr.cB.p fr.cB.i - 1)) + s0 ≤
      2 * (hmax v + 1 + n) + 2 := by
    rcases le_total (hmax fr.cA.stage + 1)
      (R0.s + 1 + (S3Core.clock k fr.cB.p fr.cB.i - 1)) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have bM : bit (M v n) ≤ bit (hmax fr.cA.stage + 1) := Theorem6.bit_le (by omega)
  have RY : R0.Y = (fr.cA.stage + R0.N) / 2 := by
    show (R0.a + R0.N) / 2 = _
    rw [hα]
  have fy : IsFusible ((fr.cA.stage + R0.N) / 2) := by rw [← RY]; exact R0.fusY
  have y1 : 1 < (fr.cA.stage + R0.N) / 2 := by rw [← RY]; exact R0.one_lt
  obtain ⟨d, m, tr, pp⟩ := Leaf_smalledge.gap_bottom_walk data.fv n lL
    (fun p hp hp' => price p hp hp') gL Lv (by omega) fy gy fit (by linarith)
  refine ⟨hmax ((fr.cA.stage + R0.N) / 2) + 1 + m, d, ?_, by omega, by omega⟩
  rw [RY]
  exact ⟨d, m, tr.lower (by linarith), le_rfl, le_rfl⟩

/-- **The top above v at zero carry**. If the top `R0 = (α, β)` lies above v, the lowering
from the entry lemma's top keeps the lag (`R0.s = s₀`, so `s(α,β) + m_B ≤ k + 1`), and R0 is on grid `k + 1` and at
most `Z v`. An entry at or below v would reach R0 (fixed step or reset), and a lag rise from an entry above
v lands at or below v (`rise_above_of`); both contradict `v < R0.Y`. -/
theorem above_entry {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y) :
    R0.s + S3Core.clock k fr.cB.p fr.cB.i ≤ k + 1 ∧ EnxLimit.Grid R0.Y (k + 1) ∧
      R0.Y ≤ v + 2 * gapOf v := by
  obtain ⟨γ, Zw, s0, E, βγ, -, pr0, ZB, -, sm, Ea, Eb, Es, EY, gE, kM, sle⟩ :=
    entry_frame data hk fr R0 R0a R0b
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have hβ : R0.b.val = fr.cB.stage := R0b.trans fr.cB.run
  have fv := data.fv
  have e01 : e = 0 ∨ e = 1 := by
    rcases Leaf_headlevel.column data hk he with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inr h
    · exact h
  have RZ : R0.Y ≤ v + 2 * gapOf v := by
    have t := top_le_star data hk fr R0 R0a R0b
    have z := Leaf_headrow.star_le_Zv data hk fr he e01 (le_refl fr.B)
    rw [Leaf_headlevel.Z_two] at z
    linarith
  obtain ⟨-, -, Av, -⟩ := Leaf_headrow.frame_le data hk fr
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  obtain ⟨gβ, mB0⟩ := stage_grid fr.cB
  have gβ' : EnxLimit.Grid R0.b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by rw [hβ]; exact gβ
  have bγ : R0.b.val ≤ E.b.val := by rw [hβ, Eb]; exact βγ
  have haE : R0.a = E.a := hα.trans Ea.symm
  have notReach : ∀ q c, ¬ Reach v n R0.Y q c := fun q c re =>
    absurd (reach_le_v fv R0.fusY re) (not_le.mpr hR)
  -- the entry top lies above v
  have Ev : v < E.Y := by
    by_contra ev
    have ev : E.Y ≤ v := not_lt.mp ev
    have reE : Reach v n E.Y (M v n) 0 := Leaf_abovev.entry_reach fv E ev gE kM
    rcases sle.eq_or_lt with eq | lt
    · have sg : Seg E.Y (M v n) R0.Y (M v n) 0 :=
        fixed_seg haE (by rw [Es]; exact eq.symm) bγ gβ' (by rw [Es]; omega)
      exact notReach _ _ (reE.seg sg)
    · have sg := rise_seg (p := M v n) data.ih (f := E) (g := R0) (by rw [Ea]; exact fα)
        (by rw [Ea]; exact αP) haE (by rw [Es]; exact lt) gβ' (by rw [Es]; omega)
      exact notReach _ _ (reE.seg sg)
  have hY : v < (fr.cA.stage + Zw) / 2 := by rw [← EY]; exact Ev
  -- the lowering keeps the lag
  have eq : s0 = R0.s := by
    rcases sle.eq_or_lt with eq | lt
    · exact eq
    · exfalso
      have tZ := star_lt_Z data hk fr he γ Zw s0 βγ pr0 ZB (strict_of_rise fr R0 R0a R0b γ Zw s0 pr0 lt)
      obtain ⟨q, c, re, -, -⟩ := rise_above_of data hk fr R0 R0a R0b γ Zw s0 pr0 ZB sm
        (by rw [← EY]; exact gE) hY tZ lt
      exact notReach _ _ re
  refine ⟨by rw [← eq]; exact sm, ?_, RZ⟩
  by_cases hγ : fr.cB.stage = γ.val
  · have RE : R0 = E := vframe_eq haE (by rw [hβ, Eb]; exact hγ)
    rw [RE]; exact gE
  · have tZ := star_lt_Z data hk fr he γ Zw s0 βγ pr0 ZB hγ
    have gx := align_of_lt data hk fr γ Zw s0 pr0 ZB hY tZ
    obtain ⟨gα0, -⟩ := stage_grid fr.cA
    have gα : EnxLimit.Grid fr.cA.stage (k + 1) :=
      gUp gα0 (by unfold S3Core.clock; split_ifs <;> omega)
    have gβk : EnxLimit.Grid R0.b.val (k - s0) := gUp gβ' (by omega)
    have gd := Leaf_smalledge.grid_div (gSub (gAdd gβk (gOne _)) gx) (s0 + 1)
    rw [show k - s0 + (s0 + 1) = k + 1 by omega] at gd
    rw [disp_formula R0, hα, ← eq]
    exact gAdd gα gd

end AboveEntry

/-! ## 3. The next edge is a stage witness; a rise from above v lands at or below v

`next_edge_gap_strong2` is Leaves16's `next_edge_gap_strong` with one more conclusion its proof already has:
E is a stage-`b'` witness (`orderedOmegaDerivative_bottom`), hence of infinite rank. Its strict lift L keeps
rank two (`StrictCharts.rank_iff`), and `(v, Z v]` has no rank-two point (`no_rank_two_run`), so `L ≤ v`
even when the source is the run end `Z v` itself ("L ≤ y by no_infinite_run"). -/

section Edge2
open Leaf_smalledge
open ColumnWalkCore (State Visit roof refAt k0 baseOf liftCore clock_lift)
open S3Project (Projection Lag First)
open S3Amplify (up MarkLift BottomPrice)
open Theorem6 (bit bit_pos bit_le)

theorem next_edge_gap_strong2 {P : ℚ} (ih : IH P) {b b' : OmegaBase} {a N N₁ : ℚ} {s s₁ : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (aP : a + 1 ≤ P)
    (pr₁ : Projection b' a s₁ N₁) (lt : s < s₁) :
    ∃ E, BottomPrice E ∧ OrderedOmegaDerivative b' E ∧ T^[s] a < E ∧
      E ≤ (T^[s] a + b.val + 1)/2 ∧ EnxLimit.Grid E (hmax (T^[s] a)) ∧
      (a + N₁)/2 + bit (hmax a + 1) ≤ up ((a+N)/2) ((T^[s] a + b.val + 1)/2) s E := by
  set x := T^[s] a with hx
  have fx : IsFusible x := pr.2.2.1
  have b'1 : (1:ℚ) ≤ b'.val := b'.2.2
  have bx : b'.val + 1 ≤ x := pr₁.1.2 s lt
  have x1 : 1 ≤ x := by linarith
  have iv := strip_spec x1
  set z := base x with hz
  set i := idx x with hi'
  have fz : IsFusible z := iv.1
  have lo : Theorem6.edge z i ≤ x := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : x < Theorem6.edge z (i+1) := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
  have z1 : 1 ≤ z := (base_spec x1).2.2 1 R2.one_fus (by linarith)
  have b'z : b'.val ≤ z := (base_spec x1).2.2 b'.val b'.2.1 (by linarith)
  have z1x : z + 1 ≤ x := by
    have := (Theorem6.edge_strict z).monotone (Nat.zero_le i)
    rw [Theorem6.edge_zero] at this
    linarith
  have zb : z < b.val := by linarith [pr.1.1]
  have Sb : z + gapOf z ≤ b.val := by
    by_contra! h
    exact (succ_eq fz).2 b.val b.2.1 ⟨zb, h⟩
  have key : (Theorem6.edge z i + (z + gapOf z) + 1)/2 = Theorem6.edge z (i+1) := by
    show (z + gapOf z + 1 - gapOf z / 2^i + (z + gapOf z) + 1)/2 =
      z + gapOf z + 1 - gapOf z / 2^(i+1)
    ring
  have tree := FusH.fuse _ _ _ _ (fusH_hmax fx) (fusH_hmax b.2.1) (S3Link.leg pr)
  have hY' := le_hmax tree
  have xa : x ≤ a :=
    (iterate_height ih fa (by linarith) s (fun i hi => by linarith [pr.1.2 i hi, b.2.2])).2.1
  have xP : x < P := by linarith
  have good := ih x fx xP z _ i iv
  have Tx : T x = ref x z i := StrictCharts.half_open fz lo hi
  have Tlow : z + 1 - bit (hmax z + 1 + i) ≤ T x := by
    have h1 := S3Link.T_bottom fz i
    rw [(StrictCharts.lower_endpoint fz i).1] at h1
    have h2 := StrictCharts.affine z (Theorem6.edge z i) (x - Theorem6.edge z i) i
    rw [show Theorem6.edge z i + (x - Theorem6.edge z i) = x by ring, h1] at h2
    rw [Tx, h2]
    linarith
  have Tup : T x < z + 1 := by
    have h2 := StrictCharts.affine z x (Theorem6.edge z (i+1) - x) i
    rw [show x + (Theorem6.edge z (i+1) - x) = Theorem6.edge z (i+1) by ring,
      StrictCharts.affine_top] at h2
    rw [Tx]
    linarith
  have hT : hmax z + 1 + i ≤ hmax (T x) := by
    by_contra! small
    have fT : IsFusible (T x) := by rw [Tx]; exact good.1
    have gT : EnxLimit.Grid (T x) (hmax z + i) := Splits.gridF fT (by omega)
    have g1 : EnxLimit.Grid (z + 1) (hmax z + i) := gAdd (Splits.gridF fz (by omega)) (gOne _)
    have st := gStep gT g1 Tup
    have bl : bit (hmax z + 1 + i) < bit (hmax z + i) := Theorem6.bit_lt (by omega)
    linarith
  have hxz : hmax x = hmax (ref x z i) + 1 := good.2
  rw [← Tx] at hxz
  obtain ⟨_, _, _, gE⟩ := S3Link.edge_fusion fz z1 i
  set E := Theorem6.edge z (i+1) with hE
  have EY : E ≤ (x + b.val + 1)/2 := by linarith
  have EP : E ≤ P := by
    have := pr.1.1
    have := pr.2.2.2.1
    linarith
  have gEx : EnxLimit.Grid E (hmax x) := gUp gE (by omega)
  have gap0 : x + bit (hmax x) ≤ E := gStep (Splits.gridF fx le_rfl) gEx hi
  have wE : OrderedOmegaDerivative b' E := orderedOmegaDerivative_bottom b' (i+1) fz b'z
  obtain ⟨s₂, N₂, pr₂, N₂E⟩ := S3Project.projection ih b' fx (by linarith) hi EP wE
  have hs₂ : s₂ = s₁ - s := S3Project.Lag.unique pr₂.1 (lag_shift pr₁.1 lt.le)
  have e₂ : N₂ - x = (b'.val + 1 - T^[s₁] a) / 2^(s₁ - s) := by
    have := pr₂.2.2.2.2.1
    rw [hs₂, hx, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le] at this
    exact this
  have e₁ : N₁ - a = (b'.val + 1 - T^[s₁] a) / 2^s₁ := pr₁.2.2.2.2.1
  have pos : (0:ℚ) < 2^s := by positivity
  have hN₁ : N₁ - a = (N₂ - x) / 2^s := by
    rw [e₁, e₂, div_div, ← pow_add, Nat.sub_add_cancel lt.le]
  have hN : N - a = (b.val + 1 - x) / 2^s := pr.2.2.2.2.1
  have hup : up ((a+N)/2) ((x + b.val + 1)/2) s E = a + (E - x) / 2^s := by
    show (a+N)/2 - ((x + b.val + 1)/2 - E) / 2^s = _
    rw [show N = a + (b.val + 1 - x) / 2^s by linarith]
    field_simp
    ring
  have hY := pr.2.2.2.2.2.2.2
  have mx := le_max_left (hmax x) (hmax b.val)
  have hxx : hmax x = hmax (T^[s] a) := rfl
  have hxa : hmax x + s = hmax a :=
    (iterate_height ih fa (by linarith) s (fun i hi => by linarith [pr.1.2 i hi, b.2.2])).2.2
  have bK : bit (hmax a + 1) ≤ bit (hmax x) / 2^(s+1) := by
    rw [← S3Amplify.bit_add]
    exact bit_le (by omega)
  have d1 : (N₂ - x) / 2^(s+1) ≤ (E - x) / 2^(s+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have d2 : bit (hmax x) / 2^(s+1) ≤ (E - x) / 2^(s+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have split : (E - x) / 2^s = (E - x) / 2^(s+1) + (E - x) / 2^(s+1) := by
    rw [pow_succ]; field_simp; ring
  have mid : (a + N₁)/2 = a + (N₂ - x) / 2^(s+1) := by
    rw [show N₁ = a + (N₂ - x) / 2^s by linarith, pow_succ]
    field_simp
    ring
  refine ⟨E, S3Link.positive_edge_price ih fz z1 i EP (Translate.translate_price fz z1),
    wE, hi, EY, gEx, ?_⟩
  rw [hup, mid]
  linarith

end Edge2

section AboveZeroSec
variable {P v X V : ℚ} {H k : ℕ}
open Leaf_lowering Leaf_entry Leaf_toplag Leaf_abovev Leaf_abovev2

/-- **One lag rise from a position above v** (first case, for any fixed larger argument): from
`f` above v on grid M and at most `Z v`, a smaller step to `g` with a larger lag is reached from
`𝒞(v, n)`, with landing `q + t ≥ 2M + 2` and the new lag paid, `t' + ν + 1 ≤ q`. -/
theorem rise_step {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    {f g : VFrame} (ha : g.a = f.a) (fa : IsFusible f.a) (aP : f.a + 1 ≤ P) (lt : f.s < g.s)
    (hv : v < f.Y) (fZ : f.Y ≤ v + 2 * gapOf v) (gW : EnxLimit.Grid f.Y (M v n))
    {ν : ℕ} (gb : EnxLimit.Grid g.b.val ν) (hν : f.s + ν + 1 ≤ M v n) :
    ∃ q c, Reach v n g.Y q c ∧ 2 * M v n + 2 ≤ q + f.s ∧ g.s + ν + 1 ≤ q := by
  have hMd : M v n = hmax v + 1 + n := rfl
  have v0 : 0 < v := by linarith [data.band]
  have NP : f.N ≤ P := by have := Leaf_rowcases.vN_le f; linarith
  have hWd : f.Y = (f.a + f.N) / 2 := rfl
  have hWM : hmax ((f.a + f.N) / 2) ≤ M v n :=
    Leaf_abovev2.window_hmax data.fv v0 f.fusY hv fZ gW (by omega)
  have pr₁ : S3Project.Projection g.b f.a g.s g.N := by rw [← ha]; exact g.proj
  obtain ⟨E, bp, wE, xE, EY, gEx, gap⟩ := next_edge_gap_strong2 data.ih fa f.proj NP aP pr₁ lt
  have Lm := S3Link.markLift data.ih fa f.proj NP
  have top := Lm.top
  have deep := Lm.deep
  have gE : EnxLimit.Grid E (M v n - f.s) := gUp gEx (by omega)
  obtain ⟨lL, gL, price⟩ := Lm.bottom bp xE EY (by omega) gE
  rw [show M v n - f.s + f.s = M v n by omega] at gL price
  have LW := S3Amplify.up_le (s := f.s) (Y := (f.a + f.N) / 2) EY
  have aN := f.proj.2.1.1
  have Lv : S3Amplify.up ((f.a + f.N) / 2) ((T^[f.s] f.a + f.b.val + 1) / 2) f.s E ≤ v := by
    by_contra h
    obtain ⟨pre, -⟩ := S3Link.lift_window data.ih f.b f.s fa f.proj NP E xE EY
    have LP : S3Amplify.up ((f.a + f.N) / 2) ((T^[f.s] f.a + f.b.val + 1) / 2) f.s E ≤ P := by
      linarith
    have r2 := (StrictCharts.rank_iff pre data.ih LP 2).mpr (wE.infinite 2)
    exact Leaves15.no_rank_two_run data.fv (not_le.mp h) (by linarith [hWd]) r2
  have gy := Leaf_smalledge.new_mid_grid data.ih fa (by linarith) pr₁ gb
  have hαW : hmax f.a + 1 ≤ hmax ((f.a + f.N) / 2) := f.proj.2.2.2.2.2.2.1
  have sα := Leaf_smalledge.lag_le_height data.ih fa (by linarith) pr₁.1
  have fit : max (hmax f.a + 1) (g.s + 1 + ν) + f.s ≤ 2 * (hmax v + 1 + n) + 2 := by
    rcases le_total (hmax f.a + 1) (g.s + 1 + ν) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have bM : bit (M v n) ≤ bit (hmax f.a + 1) := Theorem6.bit_le (by omega)
  have RY : g.Y = (f.a + g.N) / 2 := by
    show (g.a + g.N) / 2 = _
    rw [ha]
  have fy : IsFusible ((f.a + g.N) / 2) := by rw [← RY]; exact g.fusY
  have y1 : 1 < (f.a + g.N) / 2 := by rw [← RY]; exact g.one_lt
  obtain ⟨d, m, tr, pp⟩ := Leaf_smalledge.gap_bottom_walk data.fv n lL
    (fun p hp hp' => price p hp hp') gL Lv (by omega) fy gy fit (by linarith)
  refine ⟨hmax ((f.a + g.N) / 2) + 1 + m, d, ?_, by omega, by omega⟩
  rw [RY]
  exact ⟨d, m, tr.lower (by linarith), le_rfl, le_rfl⟩

/-- Lowering the smaller argument at a fixed larger one strictly lowers the projection
(`S3Project.midpoint_strict_stage`). -/
theorem Y_lt_of_b {f g : VFrame} (ha : g.a = f.a) (bb : g.b.val < f.b.val) : g.Y < f.Y := by
  have h1 := g.proj.2.1
  have h2 := f.proj.2.1
  rw [← ha] at h2
  have := S3Project.midpoint_strict_stage bb h1 h2
  show (g.a + g.N) / 2 < (f.a + f.N) / 2
  rw [← ha]
  exact this

theorem sj_lt_succ {x : ℚ} (fx : IsFusible x) (i : ℕ) : Splits.sj x i < Splits.sj x (i + 1) := by
  rw [Leaf_limitmove.sj_succ fx i]
  linarith [gapOf_pos (Splits.sj x i)]

theorem sj_lt_sj {x : ℚ} (fx : IsFusible x) {i j : ℕ} (h : i < j) : Splits.sj x i < Splits.sj x j :=
  (sj_lt_succ fx i).trans_le (sj_le_sj x (by omega))

/-- **B's run members are on B's clock grid** (run members through the stage have depth below the
clock): the stage is on grid `m_B − 1`, and a positive stage is a successor of height `h(b) + j_B`. -/
theorem runB_grid (fr : Frame P v X V H k) {t : ℕ} (ht : t ≤ fr.cB.j) :
    EnxLimit.Grid (Splits.sj fr.cB.core t) (S3Core.clock k fr.cB.p fr.cB.i - 1) := by
  have fb : IsFusible fr.cB.core := fr.cB.limit.1
  obtain ⟨gβ, -⟩ := stage_grid fr.cB
  rcases Nat.eq_zero_or_pos fr.cB.j with h0 | hpos
  · rw [show Splits.sj fr.cB.core t = fr.cB.stage by
      rw [← fr.cB.run, show t = fr.cB.j by omega]]
    exact gβ
  · have sβ : IsSucc (Splits.sj fr.cB.core (fr.cB.j - 1 + 1)) := Theorem6.run_point_succ' fb _
    rw [show fr.cB.j - 1 + 1 = fr.cB.j by omega, fr.cB.run] at sβ
    have hβ : hmax fr.cB.stage ≤ S3Core.clock k fr.cB.p fr.cB.i - 1 := by
      obtain ⟨p, fp, ep⟩ := sβ
      by_contra h
      have c := succ_choice fp (S3Core.clock k fr.cB.p fr.cB.i - 1) (by rw [← ep]; omega)
      rw [← ep] at c
      exact c gβ
    have e := hmax_sj fb fr.cB.j
    rw [fr.cB.run] at e
    exact Splits.gridF (fus_sj fb t) (by rw [hmax_sj fb]; omega)

/-- **Zero carry is off the bottom** (`column`, `carry_at_D`): at `D ≤ h(v) + n` the carry is one. -/
theorem zero_off_bottom {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k) (e0 : e ≤ 0) :
    hmax v + n < D ∧ k + 1 = M v n := by
  have hD : hmax v + n < D := by
    by_contra hD
    push_neg at hD
    have kD : k = D := by rw [hk]; unfold k0; omega
    have h := he
    rw [kD, carry_at_D data] at h
    have : e = 1 := by exact_mod_cast h
    omega
  exact ⟨hD, by rw [hk]; unfold k0 M; omega⟩

/-- **Above v the smaller run keeps the lag and the grid**: down a smaller run from a position on
grid M, at most `Z v`, with lag floor `t + m_B ≤ M`, every position above v has the top's lag, is on grid M
and at most `Z v`. A lag rise between two positions above v would land at or below v (`rise_step`). -/
theorem above_prefix {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {j0 iB : ℕ}
    (hGa : ∀ i ≤ j0, (G i).a = A) (hGb : ∀ i ≤ j0, (G i).b.val = Splits.sj fr.cB.core i)
    (hj0 : j0 ≤ fr.cB.j) (fA : IsFusible A) (AP : A + 1 ≤ P)
    (lag0 : (G j0).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n)
    (g0 : EnxLimit.Grid (G j0).Y (M v n)) (z0 : (G j0).Y ≤ v + 2 * gapOf v)
    (ab : ∀ t, iB < t → t ≤ j0 → v < (G t).Y) :
    ∀ t, iB < t → t ≤ j0 → (G t).s = (G j0).s ∧ EnxLimit.Grid (G t).Y (M v n) ∧
      (G t).Y ≤ v + 2 * gapOf v := by
  have mB0 := (stage_grid fr.cB).2
  have v0 : 0 < v := by linarith [data.band]
  have hM : hmax v + 1 ≤ M v n := by unfold M; omega
  have fb : IsFusible fr.cB.core := fr.cB.limit.1
  have key : ∀ d t, j0 - t = d → iB < t → t ≤ j0 → (G t).s = (G j0).s ∧
      EnxLimit.Grid (G t).Y (M v n) ∧ (G t).Y ≤ v + 2 * gapOf v := by
    intro d
    induction d with
    | zero =>
      intro t e _ h2
      obtain rfl : t = j0 := by omega
      exact ⟨rfl, g0, z0⟩
    | succ d ih =>
      intro t e h1 h2
      have ht : t < j0 := by omega
      obtain ⟨s1, g1, z1⟩ := ih (t + 1) (by omega) (by omega) (by omega)
      have vt := ab t h1 h2
      have v1 := ab (t + 1) (by omega) (by omega)
      have ha : (G t).a = (G (t + 1)).a := (hGa t h2).trans (hGa (t + 1) ht).symm
      have fa1 : IsFusible (G (t + 1)).a := by rw [hGa (t + 1) ht]; exact fA
      have aP1 : (G (t + 1)).a + 1 ≤ P := by rw [hGa (t + 1) ht]; exact AP
      have mono := run_mono fr (j := j0) hGa hGb ht
      have hs : (G (t + 1)).s = (G t).s := by
        by_contra hne
        have lt : (G (t + 1)).s < (G t).s := lt_of_le_of_ne mono hne
        have gb : EnxLimit.Grid (G t).b.val (S3Core.clock k fr.cB.p fr.cB.i - 1) := by
          rw [hGb t h2]; exact runB_grid fr (by omega)
        obtain ⟨q, c, re, -, -⟩ := rise_step data ha fa1 aP1 lt v1 z1 g1 gb (by omega)
        exact absurd (reach_le_v data.fv (G t).fusY re) (not_le.mpr vt)
      have hb : hmax (G t).b.val ≤ hmax (G (t + 1)).b.val := by
        rw [hGb t h2, hGb (t + 1) ht, hmax_sj fb, hmax_sj fb]; omega
      have gz := smaller_target_grid (G (t + 1)) (G t) fa1 ha hs.symm hb
      have hh := window_hmax data.fv v0 (G (t + 1)).fusY v1 z1 g1 hM
      have lt' := Y_lt_of_b (f := G (t + 1)) (g := G t) ha
        (by rw [hGb t h2, hGb (t + 1) ht]; exact sj_lt_succ fb t)
      exact ⟨hs.symm.trans s1, gUp gz hh, by linarith⟩
  exact fun t h1 h2 => key _ t rfl h1 h2

/-- **The entry of a smaller run from above v**: the first position at or below v is reached
from `𝒞(v, n)`, by a grid visit at M when the step into it keeps the lag, by the reset of `rise_step`
otherwise; either way at precision at least M and paying its lag. -/
theorem entry_step {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame} {A : ℚ} {iB : ℕ}
    (hGa : ∀ i ≤ iB + 1, (G i).a = A) (hGb : ∀ i ≤ iB + 1, (G i).b.val = Splits.sj fr.cB.core i)
    (hj : iB + 1 ≤ fr.cB.j) (fA : IsFusible A) (AP : A + 1 ≤ P)
    (lag1 : (G (iB + 1)).s + S3Core.clock k fr.cB.p fr.cB.i ≤ M v n)
    (g1 : EnxLimit.Grid (G (iB + 1)).Y (M v n)) (z1 : (G (iB + 1)).Y ≤ v + 2 * gapOf v)
    (v1 : v < (G (iB + 1)).Y) (hv : (G iB).Y ≤ v) :
    ∃ q c, M v n ≤ q ∧ (G iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ q ∧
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
    obtain ⟨q, c, re, h1, h2⟩ := rise_step data ha fa1 aP1 lt v1 z1 g1 gb (by omega)
    exact ⟨q, c, by omega, by omega, re⟩
  · have hb : hmax (G iB).b.val ≤ hmax (G (iB + 1)).b.val := by
      rw [hGb iB (by omega), hGb (iB + 1) le_rfl, hmax_sj fb, hmax_sj fb]; omega
    have gz := smaller_target_grid (G (iB + 1)) (G iB) fa1 ha hs.symm hb
    have hh := window_hmax data.fv v0 (G (iB + 1)).fusY v1 z1 g1 hM
    exact ⟨M v n, 0, le_rfl, by omega, Leaf_abovev.entry_reach data.fv (G iB) hv (gUp gz hh) le_rfl⟩

/-! ### Order 2 entered on its first run from any chain from v

`Leaf_abovev2.plan2` enters at a grid visit (precision M, count 0). After a reset entry ("On a reset
entry we use `t' + m_B ≤ K'`") the entry is a chain from v at its actual precision and count; the run lemmas
of `LeafResetReach` apply unchanged from that top. -/

theorem srun2q {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    {iB p0 d0 : ℕ} (hiB : iB ≤ fr.cB.j) (ch : Chain v (M v n) (G iB).Y p0 d0) :
    ∀ i ≤ iB, Reach v n (G i).Y (posPrec iB p0 (updS fr G 0) i) 0 := by
  have top : Reach v n (G iB).Y p0 d0 := reach_entry data.fv n data.fv (by linarith [data.band])
    le_rfl (Splits.gridF data.fv (by unfold M; omega)) le_rfl ch
  exact srun_reach data fr (G := G) (j := iB) (fun t ht => hGa t (ht.trans hiB))
    (fun t ht => hGb t (ht.trans hiB)) fr.cA.lag.1
    (by linarith [fr.cA.stage_le, data.cut]) (Or.inl rfl) top

theorem atop2q {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    {iB p0 d0 : ℕ} (hiB : iB ≤ fr.cB.j) (ch : Chain v (M v n) (G iB).Y p0 d0) :
    Reach v n (yA fr fr.cA.j) (posPrec iB p0 (fS fr G (posPrec iB p0 (updS fr G 0))) 0) 0 := by
  have run := srun2q data fr hGa hGb hiB ch 0 (Nat.zero_le _)
  rw [ps_agree_from fr G iB p0 0, ← stage_Y data hk fr hGa hGb]
  exact run

def plan2q {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    {iB p0 d0 : ℕ} (hiB : iB ≤ fr.cB.j) (ch : Chain v (M v n) (G iB).Y p0 d0) : PlanSteps fr n where
  x := v
  g := M v n
  E := G iB
  p0 := p0
  d0 := d0
  fx := data.fv
  x1 := by linarith [data.band]
  xv := le_rfl
  gx := Splits.gridF data.fv (by unfold M; omega)
  gM := le_rfl
  chain := ch
  iA := fr.cA.j
  iB := iB
  hiA := le_rfl
  hiB := hiB
  side := Or.inl rfl
  R0 := G iB
  R0a := by rw [hGa iB hiB, fr.cA.run]
  R0b := hGb iB hiB
  q1 := p0
  c1 := d0
  lower := JWalk.nil _ _ _
  G := G
  hGa := hGa
  hGb := hGb
  rS := posPrec iB p0 (updS fr G 0)
  rA := posPrec fr.cA.j (posPrec iB p0 (fS fr G (posPrec iB p0 (updS fr G 0))) 0) (updA fr)
  sAlt := fun i hi => Or.inr ⟨0, srun2q data fr hGa hGb hiB ch i hi.le⟩
  aAlt := fun i hi => Or.inr ⟨0, arun_reach_from data hk fr le_rfl
    (atop2q data hk fr hGa hGb hiB ch) i hi.le⟩

/-- **`OrdersV` with order 2 entered on its first run from a chain** (`ordersV_of_entries` with the entry
at its actual precision `p0 ≥ M` and count `d0`). -/
def ordersV_first2 {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    {iB p0 d0 : ℕ} (hiB : iB ≤ fr.cB.j) (ch : Chain v (M v n) (G iB).Y p0 d0)
    (hp0 : M v n ≤ p0) (elag : (G iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ p0)
    (e1 : Entry1 fr n) : OrdersV fr n where
  st := plan2q data hk fr hGa hGb hiB ch
  hq1 := hp0
  sStep := fun i hi _ => by
    show p0 ≤ posPrec iB p0 (updS fr G 0) i ∧
      (G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ posPrec iB p0 (updS fr G 0) i
    exact ⟨srun_floor fr (G := G) (j := iB) (fun t ht => hGb t (ht.trans hiB)) le_rfl i,
      srun_lag fr (G := G) (A := fr.cA.stage) (j := iB)
        (fun t ht => hGa t (ht.trans hiB)) (fun t ht => hGb t (ht.trans hiB)) elag i
        (Nat.le_of_lt hi)⟩
  topLag := elag
  aStep := fun i hi _ => by
    show posPrec iB p0 (fS fr G (posPrec iB p0 (updS fr G 0))) 0 + (fr.cA.j - i) ≤
      posPrec fr.cA.j (posPrec iB p0 (fS fr G (posPrec iB p0 (updS fr G 0))) 0) (updA fr) i
    exact arun_gain_from data hk fr le_rfl le_rfl i (Nat.le_of_lt hi)
  i1 := e1.i1
  hi1 := e1.hi1
  Hm := e1.Hm
  hHa := e1.hHa
  hHb := e1.hHb
  P1 := e1.P1
  hP1 := e1.hP1
  leg1 := e1.leg1
  rS1 := posPrec e1.i1 e1.P1 (updS fr e1.Hm 1)
  s1Step := fun i hi _ => by
    obtain ⟨c0, l1⟩ := e1.leg1
    have run := srun_reach data fr e1.hHa e1.hHb fr.cA.limit.1
      (by linarith [Leaf_headrow.core_le_stage fr.cA, fr.cA.stage_le, data.cut])
      (Or.inr ⟨rfl, fr.cA.limit⟩) l1
    exact ⟨⟨0, run i hi.le⟩, srun_gain data fr e1.hHa e1.hHb le_rfl i hi.le⟩

theorem ordersV_first2_idx {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {G : ℕ → VFrame}
    (hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage)
    (hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i)
    {iB p0 d0 : ℕ} (hiB : iB ≤ fr.cB.j) (ch : Chain v (M v n) (G iB).Y p0 d0)
    (hp0 : M v n ≤ p0) (elag : (G iB).s + S3Core.clock k fr.cB.p fr.cB.i ≤ p0)
    (e1 : Entry1 fr n) :
    (ordersV_first2 data hk fr hGa hGb hiB ch hp0 elag e1).st.iA = fr.cA.j ∧
      (ordersV_first2 data hk fr hGa hGb hiB ch hp0 elag e1).st.iB = iB ∧
      (ordersV_first2 data hk fr hGa hGb hiB ch hp0 elag e1).st.c1 = d0 ∧
      (ordersV_first2 data hk fr hGa hGb hiB ch hp0 elag e1).i1 = e1.i1 ∧
      (ordersV_first2 data hk fr hGa hGb hiB ch hp0 elag e1).P1 = e1.P1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The crossing sub-branch** ("If a < β … This constructs the crossing even if W₀ > v"): zero
carry, every top above v, and `a < β`. -/
def CrossAbove : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v → e ≤ 0 → ∀ R0 : VFrame,
    R0.a = Splits.sj fr.cA.core fr.cA.j → R0.b.val = Splits.sj fr.cB.core fr.cB.j → v < R0.Y →
    fr.cA.core < R0.b.val →
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ)

/-- **Zero carry, top above v, no crossing**. By the runs:
* none: the top is the frame itself, at or below v (`frame_le_v`): impossible;
* both: each order's first-run foot (V' = (α, b) with limit mate b; U = (a, β) with limit mate a) is a
  limit strictly below the top, so at or below v; both orders enter on their first runs and nothing is
  lost (`col33V_first`), order 2's entry being a grid visit or a reset (`entry_step`);
* only B (`α = a`): every position has the limit mate a, so the top is `Z v` and the next is retained;
  one order-1 unit is lost and a is eligible (else the top would have rank two);
* only A (`β = b`): symmetric with the limit mate b; one order-2 unit is lost and b is eligible.
The time row at zero carry needs only `k + h₀ ≤ c₁ + F` with `h₀ ≤ 1` there (not GainV). -/
theorem rows_above_noncross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k = k0 v n D) (fr : Frame P v X V H k) {e : ℤ} (he : (e : ℚ) = carry v X V r n H k)
    (e0 : e ≤ 0) (R0 : VFrame) (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j)
    (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j) (hR : v < R0.Y)
    (hc : R0.b.val ≤ fr.cA.core) :
    ∃ K d : ℕ, Reach v n fr.Y K d ∧ Rows fr n D e K (d : ℤ) := by
  classical
  have fv := data.fv
  have v0 : 0 < v := by linarith [data.band]
  have v1 : 1 ≤ v := by linarith [data.band]
  have hM : hmax v + 1 ≤ M v n := by unfold M; omega
  obtain ⟨hD, kM⟩ := zero_off_bottom data hk he e0
  obtain ⟨lag0, gR, zR⟩ := above_entry data hk fr he R0 R0a R0b hR
  rw [kM] at lag0 gR
  have mB0 := (stage_grid fr.cB).2
  have hα : R0.a = fr.cA.stage := R0a.trans fr.cA.run
  have fa0 : IsFusible fr.cA.core := fr.cA.limit.1
  have fb0 : IsFusible fr.cB.core := fr.cB.limit.1
  obtain ⟨-, -, Av, -⟩ := Leaf_headrow.frame_le data hk fr
  have αP : fr.cA.stage + 1 ≤ P := by have := fr.cA.above; linarith [data.cut]
  have fα : IsFusible fr.cA.stage := fr.cA.lag.1
  have R0fa : IsFusible R0.a := by rw [hα]; exact fα
  have NP0 : R0.N ≤ P := by have := Leaf_rowcases.vN_le R0; rw [hα] at this; linarith
  -- a rank-two mate would give the top rank two, impossible in `(v, Z v]`
  have noR2 : ¬ HasLeftRank 2 R0.Y := fun r2 => Leaves15.no_rank_two_run fv hR zR r2
  -- order 2's frames (α, S^i b); the top is (α, β)
  obtain ⟨G, hG⟩ := smaller_frames_free data hk fr
  have hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage := fun i hi => (hG i hi).1
  have hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i := fun i hi => (hG i hi).2
  have GR : G fr.cB.j = R0 :=
    vframe_eq (by rw [hGa _ le_rfl, R0a, fr.cA.run]) (by rw [hGb _ le_rfl, R0b])
  -- order 1's frames: (S^i a, β) and (a, S^i b)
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
  -- a projection with the limit smaller argument b is a limit (`limit_midpoint`)
  have limb : ∀ f : VFrame, f.b.val = fr.cB.core → IsFusible f.a → f.a + 1 ≤ P → ¬ IsSucc f.Y :=
    fun f hb fa hP => by
      have NP : f.N ≤ P := by have := Leaf_rowcases.vN_le f; linarith
      exact (S3Link.limit_midpoint data.ih fa f.proj NP (by rw [hb]; exact fr.cB.limit)).2.2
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
  · -- only B: α = a, every position has the limit mate a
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
    obtain ⟨q, c, hq, hlag, re⟩ := entry_step data fr (G := G) (A := fr.cA.stage)
      (iB := fr.cB.j - 1) (fun i _ => hGa i (by omega)) (fun i _ => hGb i (by omega)) (by omega)
      fα αP (by rw [hjB, GR]; exact lag0) (by rw [hjB, GR]; exact gR) (by rw [hjB, GR]; exact zR)
      (by rw [hjB, GR]; exact hR) Gv
    obtain ⟨K', d', qK, -, ch⟩ := chain_of_reach fv v1 (G (fr.cB.j - 1)).fusY
      (G (fr.cB.j - 1)).one_lt.le re
    let e1 : Entry1 fr n :=
      { i1 := fr.cB.j - 1
        hi1 := by omega
        Hm := G
        hHa := fun i hi => (hGa i (by omega)).trans αa
        hHb := fun i hi => hGb i (by omega)
        P1 := q
        hP1 := hq
        leg1 := ⟨c, re⟩ }
    let o := ordersV_first2 data hk fr hGa hGb (iB := fr.cB.j - 1) (by omega) ch (by omega)
      (by omega) e1
    have c33 : Col33V fr n D e :=
      { o := o
        margin := marginV_of_loss data hk fr o e0
          (lossV_one fr o rfl (by show fr.cB.j ≤ fr.cB.j - 1 + 1; omega) elA)
        time := by
          unfold TimeV
          refine ⟨fun h => absurd hD (not_lt.mpr h), fun _ => ⟨fun _ => ?_, fun h1 => ?_⟩⟩
          · have m1 := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
            have i1 : o.st.iA = fr.cA.j := rfl
            have i2 : o.st.iB = fr.cB.j - 1 := rfl
            have i3 : o.P1 = q := rfl
            omega
          · omega }
    exact col33V_rows data hk fr c33
  · -- only A: β = b, every position has the limit mate b
    have R0bb : R0.b.val = fr.cB.core := by rw [R0b, jb, Leaf_runarith.sj_zero]
    have elB : S3Core.Eligible fr.cB.core := (S3Core.eligible_iff fr.cB.limit).mpr fun rb =>
      noR2 (S3Link.midpoint_rank_two data.ih R0fa R0.proj NP0
        (Or.inr (Or.inr (by rw [R0bb]; exact rb))))
    have hiA : fr.cA.j - 1 ≤ fr.cA.j := Nat.sub_le _ _
    have aP : ∀ t ≤ fr.cA.j, Splits.sj fr.cA.core t + 1 ≤ P := fun t ht => by
      have := sj_le_sj fr.cA.core ht
      rw [fr.cA.run] at this
      linarith
    -- order 1: the larger run at mate β = b; its position j_A − 1 is a limit below the top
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
    let e1 := entry1_first fv fr hLa hLb hLN hiA Lv gL hHa hHb L0
    -- order 2: the first run is the top alone; enter the second run (S^i a, b) at j_A − 1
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
      exact lag0
    let o := ordersV_of_entries data hk fr e2 el2 e1
    have c33 : Col33V fr n D e :=
      { o := o
        margin := marginV_of_loss data hk fr o e0
          (lossV_two fr o (by show fr.cA.j ≤ fr.cA.j - 1 + 1; omega) rfl elB)
        time := by
          unfold TimeV
          refine ⟨fun h => absurd hD (not_lt.mpr h), fun _ => ⟨fun _ => ?_, fun h1 => ?_⟩⟩
          · have m1 := le_max_left (o.P1 + o.i1) (o.st.ps 0 + o.st.iA)
            have i1 : o.st.iA = fr.cA.j - 1 := rfl
            have i2 : o.st.iB = 0 := rfl
            have hP := o.hP1
            omega
          · omega }
    exact col33V_rows data hk fr c33
  · -- both runs: both orders enter on their first runs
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
      le_rfl fα αP (by rw [GR]; exact lag0) (by rw [GR]; exact gR) (by rw [GR]; exact zR) abB
    obtain ⟨s1, g1, z1⟩ := pre (iB + 1) (by omega) (by omega)
    obtain ⟨q, c, hq, hlag, re⟩ := entry_step data fr (G := G) (A := fr.cA.stage) (iB := iB)
      (fun i _ => hGa i (by omega)) (fun i _ => hGb i (by omega)) (by omega) fα αP
      (by rw [s1, GR]; exact lag0) g1 z1 (abB (iB + 1) (by omega) (by omega)) hvB'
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
    let e1 := entry1_first fv fr hLa hLb hLN hi0 hv0 gL hHa hHb L0
    obtain ⟨K', d', qK, -, ch⟩ := chain_of_reach fv v1 (G iB).fusY (G iB).one_lt.le re
    let o := ordersV_first2 data hk fr hGa hGb hiB ch (by omega) (by omega) e1
    exact col33V_rows data hk fr (col33V_first data hk fr o e0 rfl rfl)

/-- **`AboveZero` off the crossing**: the top exists (`top_frame`); without a crossing
`rows_above_noncross` applies. -/
theorem aboveZero_of_cross (hx : CrossAbove) : AboveZero := by
  intro P v X V r n D l H data k hk fr e he hY e0 hall
  obtain ⟨R0, R0a, R0b⟩ := top_frame data hk fr
  have hR := hall R0 R0a R0b
  by_cases cr : fr.cA.core < R0.b.val
  · exact hx data hk fr e he hY e0 R0 R0a R0b hR cr
  · exact rows_above_noncross data hk fr he e0 R0 R0a R0b hR (not_lt.mp cr)

end AboveZeroSec

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaves17

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.rest_of_branches
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.star_lt_Z
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.strict_of_rise
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.align_of_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.rise_above_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.above_entry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.next_edge_gap_strong2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.rise_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.runB_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.zero_off_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.above_prefix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.entry_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.ordersV_first2
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.rows_above_noncross
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaves17.aboveZero_of_cross

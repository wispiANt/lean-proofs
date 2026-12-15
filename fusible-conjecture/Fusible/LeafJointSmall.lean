-- `LeafJointSmall`: the four case-2 inputs of `LeafJointTrace`
-- (`PairAmp`, `Witness`, `NoRun`, `ShortRun`).
module

public import Fusible.LeafJointTrace
public import Fusible.AmplifyExit

@[expose] public section

/-! **Case 2 of the joint trace, its four inputs.** `LeafJointTrace` proves the
larger reset to the pair (`Leaf_jointtrace.larger_goal`) from four named inputs. This module
proves all four, with no further hypothesis:

* `shortRun`: an eligible limit core whose roof drops a tick gets a
  positive run. The core is a run end `y + b_{h(y)}` (`1` is excluded by `Lowered`). Since a
  limit lies on a grid below its height (`EnxLimit.limit_grid`), the core has depth exactly
  `h(y)`, so its clock `m` exceeds `h(y)` and the lowered stage `y + b_{h(y)} − b_m` is
  `S^{m−h(y)} y`, a proper successor of `y`.
* `noRun`: in case 2 arm A's new stage is a limit. A
  positive run would end at or above the old core a, so the first witness `N ∈ (a', a]` would
  sit in the open successor run of `a'` or at its rank-one end, where no point has left rank two
  (`run_rank_two`).
* `witness`: with `I = 0`, `a' = a − b_{m}` and `a' < N ≤ a`, upward
  rounding to the grid-m roof a keeps the stage (`S3Transport.stage_round_up_to_grid_roof`).
* `pairAmp`: `Translate`'s `amplify_priced` (amplification
  with MarkLift, the next edge and the translate price discharged) at `j = 0`. Its inputs:
  `a ≥ 2` ("necessarily at least 2") from the witness; `15/8 ≤ T^s a` from
  `AmplifyExit`'s `last_step`; `b = 1 ∨ b ≥ 5/4`; `N ≤ P`; a on grid `K − 1`. At
  least one step elapses because `Y = (a+N)/2 > a` (`cell_labels`).

`jointTrace_small` restates `Leaf_jointtrace.jointTrace` with these four discharged: only
`SmallerFirst` and `ThreeShifts` remain. Nothing is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointsmall
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open Leaf_jointtrace (stage_core stage_grid)
noncomputable section

/-! ## The open successor run carries no rank ("such a run has no intervening limits") -/

/-- `(1/2)^i` bounds `1/2^(h+i+1)`. -/
theorem pow_small (h i : ℕ) : (1:ℚ) / 2 ^ (h + (i + 1)) ≤ (1/2) ^ i := by
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- No point strictly inside the successor run of an occupied z (below `z + b_{h(z)}`) has
left rank one. -/
theorem run_rank_one {z y : ℚ} (fz : IsFusible z) (zy : z < y)
    (yZ : y < z + 1 / 2 ^ hmax z) : ¬ HasLeftRank 1 y := by
  intro h
  have h' : IsFusible y ∧ ∀ t < y, ∃ q, t < q ∧ q < y ∧ HasLeftRank 0 q := h
  obtain ⟨-, near⟩ := h'
  have ex : ∃ i, y < Splits.sj z (i+1) := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one
      (show (0:ℚ) < z + 1 / 2 ^ hmax z - y by linarith) (show (1/2:ℚ) < 1 by norm_num)
    refine ⟨i, ?_⟩
    rw [Splits.sj_c, Splits.two_gap]
    have := pow_small (hmax z) i
    linarith
  classical
  obtain ⟨i, hi, lo⟩ : ∃ i, y < Splits.sj z (i+1) ∧ Splits.sj z i ≤ y := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | hpos
    · rw [h0, RunWords.sj_zero]; exact zy.le
    · have := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
      rw [show Nat.find ex - 1 + 1 = Nat.find ex by omega] at this
      exact not_lt.mp this
  have fi := (Splits.sj_fus fz i).1
  rw [RunWords.sj_succ fz] at hi
  unfold gapOf at hi
  rcases lo.lt_or_eq with lt | eq
  · obtain ⟨q, q1, q2, rq⟩ := near _ lt
    exact (succ_eq fi).2 q rq.fusible ⟨q1, by linarith⟩
  · have hpos : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, RunWords.sj_zero] at eq; linarith
      · exact h0
    have fi' := (Splits.sj_fus fz (i-1)).1
    have e2 := RunWords.sj_succ fz (i-1)
    rw [show i - 1 + 1 = i by omega] at e2
    unfold gapOf at e2
    have gp : (0:ℚ) < 1 / 2 ^ (hmax (Splits.sj z (i-1)) + 1) := by positivity
    obtain ⟨q, q1, q2, rq⟩ := near (Splits.sj z (i-1)) (by linarith)
    exact (succ_eq fi').2 q rq.fusible ⟨q1, by linarith⟩

/-- **The run and its end have no left rank two ("the open successor run and its
rank-one endpoint could not contain that witness").** -/
theorem run_rank_two {z y : ℚ} (fz : IsFusible z) (zy : z < y)
    (yZ : y ≤ z + 1 / 2 ^ hmax z) : ¬ HasLeftRank 2 y := by
  intro h
  have h' : IsFusible y ∧ ∀ t < y, ∃ q, t < q ∧ q < y ∧ HasLeftRank 1 q := h
  obtain ⟨q, q1, q2, rq⟩ := h'.2 z zy
  exact run_rank_one fz q1 (by linarith) rq

/-! ## ShortRun -/

/-- **`Leaf_jointtrace.ShortRun`, proved.** An eligible limit core whose roof drops a tick
gets a positive new run. `Lowered` excludes `1`; a run end `z = y + b_{h(y)}` has depth `h(y)`
(a limit `y` lies on a grid below `h(y)`, `EnxLimit.limit_grid`), so its clock `m > h(y)` and
`z − b_m = S^{m−h(y)} y` ("a sufficiently fine subtraction is a successor of that
exact depth, whose run ends at the given limit"). -/
theorem shortRun : Leaf_jointtrace.ShortRun := by
  intro P v A A' k c c' hj el low
  obtain ⟨z1, hs, -, -⟩ := low
  have hz := stage_core c hj
  rcases el with e1 | ⟨y, ly, ey⟩
  · rw [hz, e1] at z1; exact absurd z1 (lt_irrefl 1)
  obtain ⟨e, le⟩ := StrictCharts.least_exists c.lag.1
  have de := c.depth e le
  have hy : hmax y ≤ e := by
    by_contra! small
    obtain ⟨t, ht⟩ : ∃ t, hmax y = t + 1 := ⟨hmax y - 1, by omega⟩
    obtain ⟨n, nh, gy⟩ :=
      EnxLimit.limit_grid y ly.1 (EnxLimit.leftLim_of_lim ly.1 ly.2.1 ly.2.2)
    have gz : EnxLimit.Grid c.core t := by rw [← hz]; exact gUp le.1 (by omega)
    have gy' : EnxLimit.Grid y t := gUp gy (by omega)
    have d := gSub gz gy'
    rw [ey, Splits.two_gap, show y + 1 / 2 ^ hmax y - y = 1 / 2 ^ hmax y by ring, ht] at d
    exact Splits.not_grid_half _ d
  obtain ⟨t, ht⟩ : ∃ t, S3Core.clock k c.p c.i = hmax y + (t + 1) :=
    ⟨S3Core.clock k c.p c.i - hmax y - 1, by omega⟩
  have st' : c'.stage = Splits.sj y (t+1) := by
    rw [hs, hz, ey, Splits.sj_c, Splits.two_gap, ht, ColumnWalkCore.bit_eq]
  have := S3Core.core_unique ly c'.limit (st'.symm.trans c'.run.symm)
  omega

/-! ## NoRun -/

/-- **`Leaf_jointtrace.NoRun`, proved.** In case 2 (`Larger`: the order is kept and
`N(b',a') ≤ a`) arm A's new stage is a limit. If its run `I` were positive, the lowered stage
`a − b_m = S^I a'` with `h(a') + I ≤ m` (`run_clock`) would give `a ≤ a' + b_{h(a')}`, the end of
the run of a'. The first witness N of stage ≥ b' lies in `(a', a]` and has infinite left rank,
but nothing in `(a', a' + b_{h(a')}]` has left rank two (`run_rank_two`). -/
theorem noRun : Leaf_jointtrace.NoRun := by
  intro P v X V r n D l H k data Y kk st fr S n1 lg
  obtain ⟨⟨⟨-, sA, -, cA⟩, -⟩, NB⟩ := lg
  by_contra hj
  have pos : 0 < fr.cA.j := Nat.pos_of_ne_zero hj
  have rc := fr.cA.run_clock pos
  rw [cA] at rc
  have e : Splits.sj fr.cA.core fr.cA.j =
      st.cA.core - bit (S3Core.clock k st.cA.p st.cA.i) := by
    rw [fr.cA.run, sA, stage_core st.cA S.ja]
  rw [Splits.sj_c, Splits.two_gap] at e
  have bm : bit (S3Core.clock k st.cA.p st.cA.i) ≤ bit (hmax fr.cA.core + fr.cA.j) :=
    Theorem6.bit_le (by omega)
  have bq : bit (hmax fr.cA.core + fr.cA.j) = 1 / 2 ^ (hmax fr.cA.core + fr.cA.j) := rfl
  obtain ⟨aN, wN, -⟩ := fr.proj.2.1
  exact run_rank_two fr.cA.limit.1 aN (by linarith) (wN.infinite 2)

/-! ## Witness -/

/-- **`Leaf_jointtrace.Witness`, proved.** With `I = 0` (`noRun`) the new core is
`a' = a − b_m`, and the first witness N of stage ≥ b' satisfies `a' < N ≤ a`. The old core a
lies on grid m (`stage_grid`) and below P, so upward rounding keeps the stage
(`S3Transport.stage_round_up_to_grid_roof`): a has stage at least b'. -/
theorem witness : Leaf_jointtrace.Witness := by
  intro P v X V r n D l H k data Y kk st fr S n1 lg
  have i0 := noRun data st fr S n1 lg
  obtain ⟨⟨⟨-, sA, -, -⟩, -⟩, NB⟩ := lg
  have hα := stage_core st.cA S.ja
  have gα : EnxLimit.Grid st.cA.core (S3Core.clock k st.cA.p st.cA.i) := by
    rw [← hα]; exact stage_grid st.cA
  have BP : st.cA.core ≤ P := by
    have := st.cA.stage_le; have := data.cut; rw [← hα]; linarith
  have e : fr.cA.core = st.cA.core - bit (S3Core.clock k st.cA.p st.cA.i) := by
    rw [← stage_core fr.cA i0, sA, hα]
  obtain ⟨aN, wN, -⟩ := fr.proj.2.1
  exact S3Transport.stage_round_up_to_grid_roof data.ih (baseOf fr.cB) gα BP
    (by rw [← e]; exact aN) NB wN

/-! ## PairAmp -/

/-- A limit `b ≥ 1` is `1` or at least `5/4` (the run of 1 ends at 5/4, "b ≥ 5/4"). -/
theorem one_or_five_quarters {b : ℚ} (lb : Limit b) (b1 : 1 ≤ b) : b = 1 ∨ 5/4 ≤ b := by
  rcases b1.eq_or_lt with e | lt
  · exact Or.inl e.symm
  right
  by_contra! small
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one
    (show (0:ℚ) < 5/4 - b by linarith) (show (1/2:ℚ) < 1 by norm_num)
  have run := Walk6.run_below_limit R2.one_fus lb.1 lb.2.2 lt (i+1)
  rw [Splits.sj_c, Splits.two_gap, R2.hmax_one_eq] at run
  have := pow_small 2 i
  have q : (1:ℚ) / 2 ^ 2 = 1/4 := by norm_num
  linarith

/-- **`Leaf_jointtrace.PairAmp`, proved.** Amplification at `j = 0` with all its lifts and prices
discharged (`Translate.amplify_priced`), from the cell over Y at precision `K = h(Y)+1+kk` to
the old core a with precision at least `2K − s + 2`. Its range inputs: a ≥ 2 because a is a
witness (`witness`, `infinite_left_rank_ge_two`; "necessarily at least 2"), so
`15/8 ≤ T^s a` (`s = 0`, or the last strict step from `T^{s−1} a ≥ b+1 ≥ 2`,
`Leaf_amplifyexit.last_step`); `b = 1 ∨ b ≥ 5/4`; `x < 2` when `b = 1` (lag); `N − a ≤ 1`, so
`N ≤ v + 1 ≤ P`; a on grid `K − 1` since `h(a) + 1 ≤ h(Y)` (10). At least one step elapses: a zero-step trace would put Y = (a+N)/2 at a, but N > a. -/
theorem pairAmp : Leaf_jointtrace.PairAmp := by
  intro P v X V r n D l H k data Y kk st fr Su n1 lg
  have wB := witness data st fr Su n1 lg
  have a2 : 2 ≤ st.cA.core := infinite_left_rank_ge_two wB.infinite
  have pr := st.proj
  have hα := stage_core st.cA Su.ja
  have b1 : 1 ≤ (baseOf st.cB).val := (baseOf st.cB).2.2
  have NP : st.N ≤ P := by
    have e := pr.2.2.2.2.1
    have bx := pr.2.2.2.1
    have xb := pr.1.1
    have d : ((baseOf st.cB).val + 1 - T^[st.s] st.cA.core) / 2 ^ st.s ≤
        (baseOf st.cB).val + 1 - T^[st.s] st.cA.core :=
      div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    have := st.cA.stage_le; have := data.cut
    linarith
  have lo : 15/8 ≤ T^[st.s] st.cA.core := by
    rcases Nat.eq_zero_or_pos st.s with h0 | hpos
    · rw [h0]; show (15/8:ℚ) ≤ st.cA.core; linarith
    · have stay := pr.1.2 (st.s - 1) (by omega)
      rw [show st.s = (st.s - 1) + 1 by omega, Function.iterate_succ_apply']
      exact Leaf_amplifyexit.last_step (by linarith)
  have core : (baseOf st.cB).val = 1 ∨ 5/4 ≤ (baseOf st.cB).val :=
    one_or_five_quarters st.cB.limit (WalkAdapter.core_one st.cB)
  have unit : (baseOf st.cB).val = 1 → T^[st.s] st.cA.core < 2 := by
    intro h; have := pr.1.1; rw [h] at this; linarith
  have grid : EnxLimit.Grid (S^[0] st.cA.core) (hmax ((st.cA.core + st.N)/2) + kk) :=
    Splits.gridF st.cA.limit.1 (by have := pr.2.2.2.2.2.2.1; omega)
  obtain ⟨d, m, path, gain⟩ :=
    Translate.amplify_priced data.ih st.cA.limit.1 pr NP st.cA.limit lo core unit 0 grid
  have d1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | pos
    · exfalso
      subst h0
      have eq : cellR ((st.cA.core + st.N)/2) kk = cellR st.cA.core m := path.at_end
      have l1 := Leaf_amplifyexit.cell_labels pr.2.2.2.2.2.1 kk
      have l2 := Leaf_amplifyexit.cell_labels st.cA.limit.1 m
      rw [eq] at l1
      have hY : (st.cA.core + st.N)/2 = st.cA.core := l1.1.symm.trans l2.1
      have := pr.2.1.1
      linarith
    · exact pos
  have eY : (st.cA.core + st.N) / 2 = Y := Su.hY
  rw [eY] at path gain
  exact ⟨d, m, d1, path, gain⟩

/-! ## The joint trace with case 2 discharged -/

/-- **`Leaf_jointlanding.JointTrace` under `SmallerFirst` and
`ThreeShifts` only.** `LeafJointTrace`'s `jointTrace` with its four case-2 inputs
proved here. -/
theorem jointTrace_small (h1 : Leaf_jointtrace.SmallerFirst) (h3 : Leaf_jointtrace.ThreeShifts) :
    Leaf_jointlanding.JointTrace :=
  Leaf_jointtrace.jointTrace h1 pairAmp witness noRun shortRun h3

/-- **`CWDouble.JointMove`** under `SmallerFirst` and `ThreeShifts` only. -/
theorem jointMove_small (h1 : Leaf_jointtrace.SmallerFirst) (h3 : Leaf_jointtrace.ThreeShifts) :
    CWDouble.JointMove :=
  Leaf_jointtrace.jointMove h1 pairAmp witness noRun shortRun h3

#print axioms pow_small
#print axioms run_rank_one
#print axioms run_rank_two
#print axioms shortRun
#print axioms noRun
#print axioms witness
#print axioms one_or_five_quarters
#print axioms pairAmp
#print axioms jointTrace_small
#print axioms jointMove_small

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointsmall

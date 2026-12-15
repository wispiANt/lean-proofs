-- `LeafExitHead`: ExitBelowV bypassed at the head.
module

public import Fusible.IntegrationBase

@[expose] public section

/-! **The exit at the head, without ExitBelowV.** In edge/bottom the column walk may still sit at
the head v at the exit column l (`State.Top`: `Y = v`, `d₀ = −1`, level one, `τ ≥ 0`). There the
exit projection *is* v (`Leaf_headatl.exit_proj_eq`), so no trace from r reaches it and the old
exit count (`Integration.Exit`, via `ColumnWalk2.HeadAtL`) could only hold by non-occurrence
(`Leaf_headatl.headAtL_iff`), which is what `ExitBelowV` asked for.

Here the head is kept as a certificate instead:
* `HeadExit`: Exit's objects (lag, core, first witness, threshold lag) with `Y = v`, the
  prepended head visit as a one-step trace from the cell over Y to r (time −1), and
  the budgets of (12) with `K ≥ l+1` (from `τ ≥ 0`).
* `ExitH = Exit ∨ HeadExit`, `WalkH`: the walk ends at a real exit or at the head
  (`walk_leavesH`, from the same leaves as `Leaves9.walk_leaves9` minus ExitBelowV).
* Consumers keep their exact conclusions: stage one (`bind_visitH`; the head is impossible
  there since `Y = 3/2 < 2 < v`) and HigherVisit (`higherVisitH_proved`: AmplifyExit from the
  head cell, first step stripped since that step lands on r; `a < 2` is impossible since then
  `Y < 2 < v`). Both Walk callers are rebuilt: `zero_tailH` and the reuse `reuseH`
  (through `finite_caseTWH`), up to `no_minimalH` with ExitBelowV gone.

Nothing of Integration, IntegrationBase, WalkAdapter, ColumnWalkCore, ColumnWalk2 or
HigherVisitProof is restated; `columnWalkH`, `walk_provedH`, `higher_head`, `zero_tailH`,
`reuseH`, `finite_caseTWH` and `no_minimalH` are the compiled proofs of `columnWalk2`,
`walk_proved`, `higherVisit_proved`, `zero_tail`, `reuse`, `finite_caseTW` and `no_minimal9`
with the exit type widened. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

/-! ## The exit interface -/

/-- **The head certificate at the exit column (visit at the prepended head).** Exit's objects for V's core a and the first witness N; the projection is the
head, `Y = (a+N)/2 = v`; the visit is the cell over Y at index k, one step before r (time −1); and
the budgets of (12) with `K = h(Y)+1+k ≥ l+1` (τ ≥ 0 at the head). -/
def HeadExit (v V r : ℚ) (l H : ℕ) : Prop :=
  ∃ (α a N : ℚ) (p i j s k δA δB : ℕ),
    StrictLag V p α i ∧ Limit a ∧ 1 ≤ a ∧ a ≤ α ∧ α = S^[j] a ∧
    a < N ∧ InfiniteLeftRank N ∧ (∀ z, a < z → InfiniteLeftRank z → N ≤ z) ∧
    T^[s] a < 2 ∧ (∀ t < s, 2 ≤ T^[t] a) ∧
    (a+N)/2 = v ∧ CellTrace 2 (cellR ((a+N)/2) k) 1 r ∧
    let K := hmax ((a+N)/2) + 1 + k
    let M := l + 1 - p - (if i = 0 then 0 else 1)
    δA + δB ≤ 1 ∧ M+1 ≤ K+δA ∧ s+(H-l)+j ≤ K+1+δB ∧ l+1 ≤ K

/-- The exit interface: a real exit (`Integration.Exit`) or the head certificate. -/
def ExitH (v V r : ℚ) (l H : ℕ) : Prop := Integration.Exit V r l H ∨ HeadExit v V r l H

/-- Column walk with the widened exit. -/
def WalkH : Prop := ∀ {P v X V r : ℚ} {n D l H : ℕ},
  Integration.Local P v X V r n D l H → ExitH v V r l H

/-- Higher-stage exit (`Integration.HigherVisit`) on the widened exit, same conclusion. -/
def HigherVisitH : Prop := ∀ {P v X V r : ℚ} {n D l H : ℕ},
  Integration.Local P v X V r n D l H → ExitH v V r l H → ¬ ExactOmega V →
  ∃ (a y : ℚ) (p i s k B : ℕ), StrictLag (V-bit H) p a i ∧ IsFusible y ∧
    CellTrace 2 r s (cellR y k) ∧
    ((a < y ∧ B = hmax y+1+k) ∨ (a = y ∧ LeastGrid (cellR y k) B)) ∧
    H-p ≤ B ∧ H ≤ s+B

/-- Fidelity: the old Walk gives the new one (the interface is only widened). -/
theorem walkH_of_walk (w : Integration.Walk) : WalkH := fun data => .inl (w data)

/-- Fidelity: the new HigherVisit gives the old one (same conclusion, more inputs). -/
theorem higherVisit_of_H (h : HigherVisitH) : Integration.HigherVisit :=
  fun data ex ne => h data (.inl ex) ne

/-! ## The column walk ending at the head -/

section Column
open ColumnWalkCore ColumnWalk2

/-- The visit at the prepended head (time −1) is one step before R. -/
theorem head_visit {v R Y : ℚ} {K : ℕ} (w : Visit v R Y K (-1)) :
    ∃ kk : ℕ, CellTrace 2 (cellR Y kk) 1 R ∧ K = hmax Y + 1 + kk := by
  obtain ⟨x0, h, d, q, kk, t1, t2, hK, hd, -⟩ := w
  have tr := trace_split t2 t1 (by omega)
  rw [show h - d = 1 by omega] at tr
  exact ⟨kk, tr, hK⟩

/-- **The exit count at the head (read at a `Top` state).** At column l with the
walk at the head (`Y = v`, `d₀ = −1`, level one, `τ ≥ 0`): for V's ceiling core and its stage-one
projection, `Y = v`, the head cell over Y is one step before r, and (12) holds with `K ≥ l+1`.
The U-on-A-side case is impossible (`Y ≤ 3/2`). -/
theorem head_count (uclock : UClock) {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ}
    (pr : S3Project.Projection omegaBaseOne c.core s N)
    (st : State P v X V H l r) (tp : st.Top) (lv : st.Level 1) (tm : 0 ≤ st.τ) :
    ∃ k δA δB : ℕ, (c.core + N) / 2 = v ∧ CellTrace 2 (cellR ((c.core + N) / 2) k) 1 r ∧
      δA + δB ≤ 1 ∧
      S3Core.clock l c.p c.i + 1 ≤ hmax ((c.core + N) / 2) + 1 + k + δA ∧
      s + (H - l) + c.j ≤ hmax ((c.core + N) / 2) + 1 + k + 1 + δB ∧
      l + 1 ≤ hmax ((c.core + N) / 2) + 1 + k := by
  have Yv := Leaf_headatl.exit_proj_eq data st tp c pr
  have lH : l < H := by have := data.deep; omega
  rcases st with ⟨A, B, sides, cA, cB, order, s', N', proj, K, d0, visit⟩
  simp only [State.Top, State.Y] at tp
  obtain ⟨hY, rfl⟩ := tp
  simp only [State.Level, State.A0, State.B0, State.mA, State.mB] at lv
  simp only [State.τ] at tm
  obtain ⟨kk, tr, hK⟩ := head_visit visit
  rcases sides with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- A is V's roof, B is U's roof.
    rw [roof_low data.gridV lH] at hA
    rw [roof_high data.gridX lH] at hB
    subst hA hB
    obtain ⟨hp, hst, hi⟩ := StrictCharts.lag_unique cA.lag c.lag
    obtain ⟨hc, hj⟩ := S3Core.core_unique cA.limit c.limit (by rw [cA.run, c.run, hst])
    obtain ⟨hb1, hj0⟩ := core_of_stage_one cB ((cB.exact_stage omegaBaseOne).mp (exact_one data))
    have hb : baseOf cB = omegaBaseOne := Subtype.ext hb1
    rw [hb, hc] at proj
    have hs := S3Project.Lag.unique pr.1 proj.1
    have hN := S3Project.First.unique pr.2.1 proj.2.1
    subst hs hN
    have mU := uclock data cB
    rw [hc] at tr hK
    rw [hp, hi, hj, hj0] at lv
    rw [hj, hj0] at tm
    generalize S3Core.clock l c.p c.i = mA at lv ⊢
    generalize S3Core.clock l cB.p cB.i = mB at lv mU
    generalize hmax ((c.core + N) / 2) = hY at hK ⊢
    rcases lv with ⟨l1, l2⟩ | ⟨l1, l2, -⟩ | ⟨l1, l2, -⟩
    · exact ⟨kk, 0, 0, Yv, tr, by omega, by omega, by omega, by omega⟩
    · exact ⟨kk, 1, 0, Yv, tr, by omega, by omega, by omega, by omega⟩
    · exact ⟨kk, 0, 1, Yv, tr, by omega, by omega, by omega, by omega⟩
  · -- A is U's roof: both cores are 1, so Y ≤ 3/2 < v (as in `Leaf_headatl.exit_proj_eq`).
    rw [roof_high data.gridX lH] at hA
    rw [roof_low data.gridV lH] at hB
    subst hA hB
    have sA : cA.stage = 1 := (cA.exact_stage omegaBaseOne).mp (exact_one data)
    obtain ⟨ha1, -⟩ := core_of_stage_one cA sA
    rw [ha1] at proj hY
    have b1 : cB.core = 1 :=
      (core_of_stage_one cB (le_antisymm (sA ▸ order) cB.lag.2.1)).1
    have hb : baseOf cB = omegaBaseOne := Subtype.ext b1
    rw [hb] at proj
    obtain ⟨-, hi⟩ := Leaf_headatl.proj_le proj
    have : (1 : ℚ) / 2 ^ s' ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have := data.band
    exfalso; linarith

/-- **The column walk with the head exit.** `WalkAdapter.ColumnWalk`'s exit count
(12), with the visit either a trace from r (`d + K ≥ l − 1`) or the head certificate. -/
def ColumnWalkH : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ (c : S3Core.CeilingCore P v V l) {s : ℕ} {N : ℚ},
    S3Project.Projection omegaBaseOne c.core s N → N ≤ V →
    ∃ k δA δB : ℕ, δA + δB ≤ 1 ∧
      S3Core.clock l c.p c.i + 1 ≤ hmax ((c.core + N) / 2) + 1 + k + δA ∧
      s + (H - l) + c.j ≤ hmax ((c.core + N) / 2) + 1 + k + 1 + δB ∧
      ((∃ d, CellTrace 2 r d (cellR ((c.core + N) / 2) k) ∧
          l ≤ d + (hmax ((c.core + N) / 2) + 1 + k) + 1) ∨
       ((c.core + N) / 2 = v ∧ CellTrace 2 (cellR ((c.core + N) / 2) k) 1 r ∧
          l + 1 ≤ hmax ((c.core + N) / 2) + 1 + k))

/-- `ColumnWalk2.columnWalk2` with `HeadAtL` replaced by `head_count`. -/
theorem columnWalkH (start : CWStart.StartTop) (refOne : RefOne) (single : CWSingle.SingleW)
    (double : Double) (top : CarryTop) (succ : CWSingle.SuccStage) (hl : HeadLimit)
    (uclock : UClock) : ColumnWalkH := by
  intro P v X V r n D l H data c s N pr _
  have Dl := data.start
  obtain ⟨st0, lv0, h0⟩ : ∃ st0 : State P v X V H D r, st0.Level 1 ∧
      ((st0.Real ∧ -1 ≤ st0.τ) ∨ (st0.Top ∧ 0 ≤ st0.τ ∧ D ≤ hmax v + n)) := by
    by_cases hc : hmax v + n < D
    · have w := data.widthOK
      unfold Integration.LocalWidth at w
      obtain ⟨-, -, -, cases⟩ := w
      have DM : M v n < D := by
        unfold M; rcases cases with ⟨_, lt, _⟩ | ⟨_, _, hD⟩ | ⟨_, _, hD⟩ <;> omega
      have key := carry_phase2 start refOne single double top data hc (D - (hmax v + n))
        (by omega)
      rw [show hmax v + n + (D - (hmax v + n)) = D by omega, refAt_eq data le_rfl] at key
      obtain ⟨st, e, he, lv, rest⟩ := key
      have e1 : e = 1 := by rw [carry_at_D data] at he; exact_mod_cast he
      subst e1
      rcases rest with ⟨re, tm⟩ | ⟨-, hM, -⟩ | ⟨-, kM, -⟩
      · exact ⟨st, lv, Or.inl ⟨re, by omega⟩⟩
      · omega
      · omega
    · obtain ⟨st, lv, tm, rt⟩ := (start data).1 (by omega)
      rcases rt with re | tp
      · exact ⟨st, lv, Or.inl ⟨re, by omega⟩⟩
      · exact ⟨st, lv, Or.inr ⟨tp, tm, by omega⟩⟩
  have key := after_D succ hl single data st0 lv0 h0 (l - D) (by omega)
  rw [Nat.add_sub_cancel' Dl] at key
  obtain ⟨st, lv, ⟨re, tm⟩ | ⟨tp, tm, -, -⟩⟩ := key
  · obtain ⟨d, k, δA, δB, tr, h0, h1, h2, h3⟩ := exit_count uclock data c pr st re lv tm
    exact ⟨k, δA, δB, h0, h1, h2, .inl ⟨d, tr, h3⟩⟩
  · obtain ⟨k, δA, δB, Yv, tr, h0, h1, h2, h3⟩ := head_count uclock data c pr st tp lv tm
    exact ⟨k, δA, δB, h0, h1, h2, .inr ⟨Yv, tr, h3⟩⟩

/-- `ColumnWalk2.columnWalk_leaves` without `HeadAtL`. -/
theorem columnWalkH_leaves (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : HeadLimit) (hd : CWCarryTop.HeadDouble) : ColumnWalkH :=
  columnWalkH (CWStart.start_top iw) CWRefOne.refOne (CWSingle.singleW succ lim)
    (CWDouble.double_proved one joint) (carryTop2 succ hl hd) succ hl CWUClock.uclock

end Column

/-- `WalkAdapter.walk_proved` on the widened exit: the objects of the visit from S3Core and
S3Project, the visit and (12) from `ColumnWalkH`. -/
theorem walk_provedH (hCol : ColumnWalkH) : WalkH := by
  intro P v X V r n D l H data
  obtain ⟨c⟩ := S3Core.ceiling_core data.ih data.belowV.le (WalkAdapter.V_le data)
    data.infiniteV data.gridV
  have fa : IsFusible c.core := c.limit.1
  have a1 : 1 ≤ c.core := WalkAdapter.core_one c
  have aα : c.core ≤ c.stage := by
    have h := S3Core.sj_ge c.core c.j
    rwa [c.run] at h
  have aV : c.core < V := by linarith [c.above]
  obtain ⟨s, N, pr, NV⟩ := S3Project.projection data.ih omegaBaseOne fa a1 aV data.belowV.le
    ((orderedOmegaDerivative_one_iff V).mpr data.infiniteV)
  obtain ⟨k, δA, δB, hδ, h1, h2, ex⟩ := hCol data c pr NV
  obtain ⟨⟨lagLo, lagHi⟩, ⟨aN, wN, firstN⟩, -⟩ := pr
  have one : (omegaBaseOne : OmegaBase).val = 1 := rfl
  have hm : S3Core.clock l c.p c.i = l + 1 - c.p - (if c.i = 0 then 0 else 1) := by
    unfold S3Core.clock; split_ifs <;> omega
  rcases ex with ⟨d, tr, h3⟩ | ⟨Yv, tr, h3⟩
  · refine .inl ⟨c.stage, c.core, N, c.p, c.i, c.j, s, d, k, δA, δB, c.lag, c.limit, a1, aα,
      ((WalkAdapter.iter_S fa c.j).1.trans c.run).symm, aN, (orderedOmegaDerivative_one_iff N).mp wN,
      fun z az iz => firstN z az ((orderedOmegaDerivative_one_iff z).mpr iz),
      by linarith [lagLo, one], fun t ht => by linarith [lagHi t ht, one], tr, ?_⟩
    dsimp only
    rw [← hm]
    exact ⟨hδ, by omega, by omega, by omega⟩
  · refine .inr ⟨c.stage, c.core, N, c.p, c.i, c.j, s, k, δA, δB, c.lag, c.limit, a1, aα,
      ((WalkAdapter.iter_S fa c.j).1.trans c.run).symm, aN, (orderedOmegaDerivative_one_iff N).mp wN,
      fun z az iz => firstN z az ((orderedOmegaDerivative_one_iff z).mpr iz),
      by linarith [lagLo, one], fun t ht => by linarith [lagHi t ht, one], Yv, tr, ?_⟩
    dsimp only
    rw [← hm]
    exact ⟨hδ, by omega, by omega, by omega⟩

/-- **Column walk without ExitBelowV.** `Leaves9.walk_leaves9`'s leaves (HeadLagPos, RhoSidePos,
ShiftRows, FixedChain, RemovalChain), through Leaves7, Leaves5 and `LeafJointMove` exactly as there,
with the head exit kept as a certificate. -/
theorem walk_leavesH (hlag : Leaf_headparts.HeadLagPos) (hrho : Leaf_headparts.RhoSidePos)
    (sr : Leaf_runarith.ShiftRows) (fc : Leaf_twoarmwalk.FixedChain)
    (rc : Leaf_twoarmwalk.RemovalChain) : WalkH := by
  have split : Leaf_limitsplit.LimitCellSplit :=
    Leaf_largerwitness.limitCellSplit (Leaf_twoarmwalk.fixedTrace fc)
  have land : Leaf_jointmove.JointLanding := Leaf_jointtrace.jointLanding
    (Leaf_limittrace.smallerFirst_chain fc Leaf_largerwitness.resetGain)
    Leaf_jointsmall.pairAmp Leaf_jointsmall.witness Leaf_jointsmall.noRun
    Leaf_jointsmall.shortRun (Leaf_rectlag.threeShifts (Leaf_twoarmwalk.runRemoval rc))
  have one : Leaf_jointmove.OneMoveAt := Leaves5.oneMoveAt (Leaves7.oneLimitAt_of_split split)
  have col : ColumnWalkH := columnWalkH_leaves
    (Leaf_initialwalk.initialWalk (Leaf_movedwalk.headWalk_of_rows
      (Leaf_headparts.headRow_of_pos hlag hrho) (Leaf_runarith.movedRows_of_shift sr)))
    Leaf_limitmove.succStage (Leaf_limitmove.limitMove (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.oneMove_of_at one) (Leaf_jointmove.jointMove land)
    (Leaf_limitmove.headLimit (Leaf_limitsplit.limitMoveCell split))
    (Leaf_jointmove.headDouble one (Leaf_jointmove.jointMoveAt land))
  intro P v X V r n D l H data
  exact walk_provedH col data

/-! ## The consumers: stage one and HigherVisit -/

section Consumers
open Integration
variable {P v X V r : ℚ} {n D l H : ℕ}

/-- **Stage one on the widened exit**, `Integration.bind_visit`'s conclusion. At the
head the projection would be `(1+2)/2 = 3/2`, but it is v > 2. -/
theorem bind_visitH (data : Local P v X V r n D l H) (one : ExactOmega V)
    (visit : ExitH v V r l H) :
    ∃ d k, CellTrace 2 r d (cellR (3/2) k) ∧
      H-l ≤ hmax (3/2)+1+k+2 ∧ l ≤ d+(hmax (3/2)+1+k)+1 := by
  rcases visit with ex | hx
  · exact bind_visit data one ex
  exfalso
  obtain ⟨α,a,N,p,i,j,s,k,δA,δB,lag,_,lo,le,_,_,inf,first,_,_,Yv,-⟩ := hx
  have exactOne : ExactOrderedOmegaDerivative omegaBaseOne V := by
    refine ⟨(orderedOmegaDerivative_one_iff _).mpr one.1, ?_⟩
    intro h
    obtain ⟨fv,near⟩ := (orderedOmegaDerivative_succ_iff _ _).mp h
    apply one.2
    refine ⟨fv,?_⟩
    intro z lt
    obtain ⟨y,zy,yv,hy⟩ := near z lt
    exact ⟨y,zy,yv,hy.infinite⟩
  have α1 : α = 1 := (lag_stage lag data.ih data.belowV.le omegaBaseOne).mp exactOne
  have a1 : a = 1 := by linarith
  have two : InfiniteLeftRank 2 := by
    rw [← one_add_one_eq_two]
    exact add_one_every_left_rank R2.one_fus le_rfl
  have n2 := le_antisymm (first 2 (by linarith) two) (infinite_left_rank_ge_two inf)
  have := data.band
  linarith

end Consumers

section Higher
open L_highervisit

/-- **HigherVisit at the head.** `L_highervisit.higherVisit_proved`
read at the head certificate: the lowered lag of `F = V − b_H` as there; `a < 2` is impossible
(`N = 2`, `Y < 2 < v`); for `a ≥ 2` AmplifyExit runs from the head cell over Y (at least one step)
and its first step is the step to r, so the trace from r has `t − 1` steps. Budgets: `K ≥ l+1`,
`s+σ+j ≤ K+1+δ_B` and `B+s ≥ 2K+2` give `B ≥ K+σ+j+1−δ_B ≥ H+1`, and `B ≥ H−p−c` as before. -/
theorem higher_head (amp : AmplifyExit) {P v X V r : ℚ} {n D l H : ℕ}
    (data : Integration.Local P v X V r n D l H) (hx : HeadExit v V r l H)
    (notExact : ¬ ExactOmega V) :
    ∃ (a y : ℚ) (p i s k B : ℕ), StrictLag (V-bit H) p a i ∧ IsFusible y ∧
      CellTrace 2 r s (cellR y k) ∧
      ((a < y ∧ B = hmax y+1+k) ∨ (a = y ∧ LeastGrid (cellR y k) B)) ∧
      H-p ≤ B ∧ H ≤ s+B := by
  obtain ⟨α, a, N, p, i, j, s, k, δA, δB, lag, la, lo, aα, αeq, aN, infN, firstN, drop,
    stay, Yv, head, loss, lft, rgt, time⟩ := hx
  try dsimp only at lft rgt time
  obtain ⟨e, ge⟩ := least_exists (data.infiniteV 0)
  have el : e ≤ l := le_of_not_gt fun lt => ge.2 _ lt data.gridV
  have deep := data.deep
  obtain ⟨pe, gc⟩ := lag_grid lag ge
  have fα := lag.1
  -- α > 1: at α = 1, V would be exact omega (lag_stage).
  have one : 1 < α := by
    rcases lag.2.1.eq_or_lt with eq | gt
    · exfalso
      apply notExact
      have ex := (lag_stage lag data.ih data.belowV.le omegaBaseOne).mpr eq.symm
      refine ⟨(orderedOmegaDerivative_one_iff V).mp ex.1, fun acc => ex.2 ?_⟩
      refine (orderedOmegaDerivative_succ_iff _ _).mpr ⟨acc.1, fun t lt => ?_⟩
      obtain ⟨y, ty, yV, iy⟩ := acc.2 t lt
      exact ⟨y, ty, yV, (orderedOmegaDerivative_one_iff y).mpr iy⟩
    · exact gt
  -- α is the limit core itself (j = 0) or a successor in its run.
  have kind : Limit α ∨ ∃ b, IsFusible b ∧ 1 ≤ b ∧ α = b + gapOf b ∧ hmax α = hmax b + 1 ∧
      0 < j := by
    rcases j with _ | j'
    · left
      rw [αeq]
      exact la
    · right
      obtain ⟨fb, hb, ab, _⟩ := MarkGain.run_facts la.1 j'
      have hα := (MarkGain.run_facts la.1 (j' + 1)).2.1
      refine ⟨S^[j'] a, fb, lo.trans ab, ?_, ?_, Nat.succ_pos j'⟩
      · show α = S (S^[j'] a)
        rw [αeq, Function.iterate_succ_apply']
      · rw [αeq]; omega
  have hα : hmax α = hmax a + j := by rw [αeq]; exact (MarkGain.run_facts la.1 j).2.1
  have kind' : Limit α ∨ ∃ b, IsFusible b ∧ 1 ≤ b ∧ α = b + gapOf b := by
    rcases kind with la' | ⟨b, fb, b1, eqb, _⟩
    · exact .inl la'
    · exact .inr ⟨b, fb, b1, eqb⟩
  -- A limit α is the core itself (j = 0).
  have limj : Limit α → j = 0 := by
    intro la'
    rcases kind with _ | ⟨b, fb, _, eqb, _, _⟩
    · by_contra jpos
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      apply la'.2.2
      rw [αeq, Function.iterate_succ_apply']
      exact ⟨_, (MarkGain.run_facts la.1 j').1, rfl⟩
    · exact (la'.2.2 ⟨b, fb, eqb⟩).elim
  -- The index bit c = [i > 0], with the grid of α and the run clock.
  obtain ⟨c, hc, cs⟩ : ∃ c, (if i = 0 then 0 else 1) = c ∧
      ((i = 0 ∧ c = 0 ∧ EnxLimit.Grid α (e - p) ∧ (0 < j → hmax α ≤ e - p)) ∨
       (0 < i ∧ c = 1 ∧ hmax α + 1 + i ≤ e - p)) := by
    rcases Nat.eq_zero_or_pos i with rfl | ipos
    · rw [cell_zero] at gc
      have gα : EnxLimit.Grid α (e - p) := by simpa using gSub gc.1 (gOne (e - p))
      refine ⟨0, if_pos rfl, .inl ⟨rfl, rfl, gα, fun jpos => ?_⟩⟩
      rcases kind with la' | ⟨b, fb, _, eqb, hb, _⟩
      · have := limj la'; omega
      · have := succ_grid_lower fb (by rw [← eqb]; exact gα)
        omega
    · exact ⟨1, if_neg (by omega), .inr ⟨ipos, rfl, cell_grid_lower fα ipos gc.1⟩⟩
  rw [hc] at lft
  have gridM : EnxLimit.Grid α (l - p - c) := by
    rcases cs with ⟨_, rfl, gα, _⟩ | ⟨_, rfl, h⟩
    · exact gUp gα (by omega)
    · exact Splits.gridF fα (by omega)
  have clock : 0 < j → hmax a + j + 1 ≤ l + 1 - p - c := by
    intro jpos
    rcases cs with ⟨_, rfl, _, h⟩ | ⟨_, rfl, h⟩
    · have := h jpos; omega
    · omega
  have pc : p + c ≤ l := by rcases cs with ⟨_, rfl, _⟩ | ⟨_, rfl, h⟩ <;> omega
  -- The strict lag of F = V - b_H.
  obtain ⟨a', i', lagF, a'α⟩ := lowered_lag (H := H) lag ge (by omega) one kind'
  rw [hc] at lagF
  rcases lt_or_ge a 2 with hi | two
  · -- 1 ≤ a < 2: N = 2 and Y < 2 < v, impossible at the head.
    exfalso
    have two : InfiniteLeftRank 2 := by
      rw [← one_add_one_eq_two]
      exact add_one_every_left_rank R2.one_fus le_rfl
    have N2 : N = 2 := le_antisymm (firstN 2 hi two) (infinite_left_rank_ge_two infN)
    have := data.band
    rw [N2] at Yv
    linarith
  · -- a ≥ 2: AmplifyExit from the head cell, first step stripped.
    have aV : a < V := by
      have le := prefix_le lag.2.2
      have lo' := (ReferenceBit.cell_bounds α i).1
      linarith
    have NP : N < P := lt_of_le_of_lt (firstN V aV data.infiniteV) data.belowV
    have gridK : EnxLimit.Grid (S^[j] a) (hmax ((a+N)/2) + k) := by
      rw [← αeq]; exact gUp gridM (by omega)
    obtain ⟨t, m, t1, path, gain⟩ := amp data.ih la two aN NP infN firstN drop stay gridK
    rw [← αeq] at path gain
    have tr := ColumnWalkCore.trace_split head path t1
    exact ⟨a', α, p + c, i', t - 1, m, hmax α + 1 + m, lagF, fα, tr,
      .inl ⟨a'α, rfl⟩, by omega, by omega⟩

end Higher

/-- **HigherVisit on the widened exit, no open input.** Real exit: `Integration.higherVisit_proved`
(`LeafMarkTransport`'s `higherVisit`); head: `higher_head` with `LeafMarkTransport`'s `amplifyExit`. -/
theorem higherVisitH_proved : HigherVisitH := by
  intro P v X V r n D l H data ex ne
  rcases ex with ex | hx
  · exact Integration.higherVisit_proved data ex ne
  · exact higher_head Leaf_marktransport.amplifyExit data hx ne

/-! ## The Walk callers rebuilt: zero tail, the reuse, and the composition -/

section Callers
open Integration
variable {C n D l K : ℕ} {P v F g X V θ r : ℚ} {H : ℕ}

/-- `Integration.zero_tail` on `WalkH` and `HigherVisitH`, line for line. -/
theorem zero_tailH (align : AlignWidth) (walk : WalkH) (rev : Reverse) (higher : HigherVisitH)
    (z : Normal C P v F g n D l X V) (zero : tail P v g n = 0) : False := by
  have f := z.failed
  have fr : IsFusible (ref P v n) := membership f.row.lim.1 f.row.iv f.ih
  have data := local_data align z (by rwa [zero, sub_zero])
  rw [zero, sub_zero] at data
  have exit := walk data
  have eq : F = V - bit (hmax g) := by simpa [zero] using z.arm
  have deep := z.deep
  have att := f.att
  have loss := f.loss
  by_cases one : ExactOmega V
  · obtain ⟨d,k,trace,b,t⟩ := bind_visitH data one exit
    obtain ⟨s,J,drop,clock,grade⟩ := gate trace
    have price := (priceC (by norm_num) drop f.ih fr data.below).2
    rw [StoppedSync.gate_price] at price
    obtain ⟨E,ge⟩ := least_exists (z.exactU.1 0)
    obtain ⟨e,gv⟩ := least_exists (one.1 0)
    have el : E ≤ l := le_of_not_gt fun lt => ge.2 _ lt (gAdd z.grid (grid_bit _))
    have vl : e ≤ l := le_of_not_gt fun lt => gv.2 _ lt z.gridV
    have hi := z.high
    have lo := data.highF
    unfold Z at hi lo
    have sum : X+V = 2*P-1 := by linarith [f.row.split.value,arms z.toBaseRow]
    rw [eq] at att loss
    have cap := rev f.ih (by linarith [f.row.band,gapOf_pos v,bit_pos l]) z.belowU
      z.exactU ge el (by linarith [f.row.band,gapOf_pos v,bit_pos (hmax g)])
      z.belowV one gv vl deep sum att (data.price _ ge)
    omega
  · obtain ⟨a,y,p,i,s,k,B,lag,fy,visit,atVisit,enough,time⟩ := higher data exit one
    rw [← eq] at lag
    have gf : EnxLimit.Grid F (hmax g) := by
      rw [eq]; exact gSub (gUp z.gridV (by omega)) (grid_bit _)
    have depth : LeastGrid F (hmax g) :=
      ⟨gf, fun j lt gj => f.offGrid (gUp gj (by omega))⟩
    exact loss.not_ge (StoppedSync.replacement_row f.row f.ih depth lag.1 lag.2.1 fy
      lag.2.2 visit atVisit enough time)

/-- **The reuse** (`Integration.reuse`, "same Walk at R") on `WalkH`, line for line. -/
theorem reuseH (walk : WalkH) (distance : Distance) (data : Local P v X V r n D l H)
    (one : ExactOmega V) (inf : InfiniteLeftRank r) (grid : EnxLimit.Grid r H)
    (below : r + bit H < P) : InfiniteLeftRank (r + bit H) := by
  obtain ⟨d,k,trace,prec,time⟩ := bind_visitH data one (walk data)
  obtain ⟨s,J,drop,clock,grade⟩ := gate trace
  obtain ⟨E,t,I,path,next,profile⟩ :=
    distance data.ih inf (infinite_left_rank_ge_two inf) data.below
  obtain ⟨eq,same⟩ := dropC_unique drop path
  have prices := congrArg hmax same
  rw [StoppedSync.gate_price,StoppedSync.gate_price] at prices
  have bound : H+2 ≤ E := by have deep := data.deep; have := profile.dist; omega
  have tiny := bit_lt (show H < E by omega)
  exact infinite_rank_round_up_unconditional (next.reach (by linarith)) (gAdd grid (grid_bit _))
    (by linarith) (by linarith [bit_pos E])

section FiniteT
open Theorem6.GridCredit

-- `Integration.finite_caseTW` with `WalkH` and `reuseH`.
set_option maxHeartbeats 1000000 in
theorem finite_caseTWH (align : AlignWidth) (walk : WalkH) (distance : Distance)
    (stage : PrefixStage) (meet : Meet) (prior : PriorVisit)
    (makeCut : Leaf_datum.MakeCutT) (lower : LowerFirst)
    (boundVisit : Leaf_datum.BoundVisitE) (pureMatch : PureMatch)
    (steps : Leaf_splitwindow.RoofStepsW)
    (rigid : Rigid) (equalLift : EqualLiftN) (shift : Shift) (newTrace : NewTrace)
    (z : Normal C P v F g n D l X V) (h : Tail C P v F g n θ X V K)
    (eq : θ = tail P v g n) {d : Descent F K} {e : Descent (ref P v n) K}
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
    have bad := reuseH walk distance localR one c.stage.2.1 h.R_grid (by rw [roof]; exact a.below)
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
  exact Leaf_splitwindow.twiceW pureMatch steps rigid equalLift shift newTrace z (by rw [eq]) fixed
    col (Leaf_splitwindow.rowWindow_of localR (by rw [eq]))

end FiniteT

/-- `Integration.no_minimal9` with `WalkH` and `HigherVisitH`. -/
theorem no_minimalH
    (hFirstRoof : FirstRoof)
    (hTieMove : TieMove) (hLastMove : LastMove) (hUpperPrice : UpperPrice)
    (hCompetingCredit : CompetingCredit) (hHalfRollback : HalfRollback) (hGap : Gap)
    (hWalk : WalkH) (hReverse : Reverse) (hHigherVisit : HigherVisitH)
    (hRoofWeak : RoofWeak) (hPersistF : PersistF) (hPersistG : PersistG)
    (hWeight : Weight) (hLowZero : LowZero) (hDifferent : Different)
    (hHighR : Leaf_highcross.HighR) (hLow : Low) (hMiddleR : MiddleR)
    (hPrefixStage : PrefixStage) (hMeet : Meet) (hPriorVisit : PriorVisit)
    (hMakeCutT : Leaf_datum.MakeCutT)
    (hLowerFirst : LowerFirst) (hBoundVisitE : Leaf_datum.BoundVisitE) (hPureMatch : PureMatch)
    (hRoofStepsW : Leaf_splitwindow.RoofStepsW) (hRigid : Rigid) (hEqualLiftN : EqualLiftN) (hShift : Shift)
    (hNewTrace : NewTrace) :
    ∀ C P v F g n, ¬ MinimalFailure.Minimal C P v F g n := by
  intro C P v F g n m
  obtain ⟨D,s,miss,inf⟩ := initial coarse_proved selectWidth_proved hFirstRoof m
  rcases m.failed.branch with ⟨lim,short⟩ | ⟨sf,eq,ord,cert,out⟩
  · obtain ⟨l,X,V,z⟩ := normalize hLastMove hUpperPrice hCompetingCredit hHalfRollback hGap
      align_proved hRoofWeak hPersistF hPersistG hWeight hLowZero (even_floor align_proved)
      m lim short s miss inf
    rcases (tail_bounds P v g n).1.eq_or_lt with zero | pos
    · exact zero_tailH align_proved hWalk hReverse hHigherVisit z zero.symm
    obtain ⟨K,h⟩ := positive_tail align_proved z.toBaseRow pos
    obtain ⟨d,e,wf,wr,c⟩ := PositiveImports.positive h
    by_cases ir : InfiniteLeftRank (ref P v n)
    · exact infinite_caseR hDifferent hHighR hLow hMiddleR h wf wr c ir
    exact finite_caseTWH align_proved hWalk distance_proved hPrefixStage hMeet hPriorVisit
      hMakeCutT hLowerFirst hBoundVisitE hPureMatch hRoofStepsW hRigid
      hEqualLiftN hShift hNewTrace z h rfl wf wr c ir
  · exact no_tie hTieMove m.failed sf eq ord cert out s miss inf

end Callers

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.walkH_of_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.higherVisit_of_H
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.head_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.head_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.columnWalkH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.columnWalkH_leaves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.walk_provedH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.walk_leavesH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.bind_visitH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.higher_head
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.higherVisitH_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.zero_tailH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.reuseH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.finite_caseTWH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_exithead.no_minimalH

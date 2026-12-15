-- `LeafFixedTrace`: `Leaf_limitcell2.FixedTrace`, with the zero-margin
-- run end derived rather than assumed.
module

public import Fusible.LeafLimitCell2

@[expose] public section

/-! `Leaf_limitcell2.FixedTrace` asks for three things about the walk of one fixed-lag limit
change: precision at least `K+1+I`, at least one step, and `I ≥ 1` when the moving margin is
zero before the increment. The argument asserts the third ("If the moving margin is zero and its
core eligible, it must be a run end, with positive new run length"). Here it is
proved:

* `Cond` with `jx = 0` and a negative moving margin (−1, zero before the increment) leaves
  only its fourth case, so the moving core `α` is eligible: `α = y + 2 g_y` for a limit `y`
  (`α = 1` is excluded by `XLowered`, "Thus 1 cannot move").
* `α`'s least grid is `h(y)` (`y` lies on a grid below `h(y)`, Lemma 2.16 `limit_grid`, and
  `α − y = 2^{-h(y)}`), and it is below the clock `m_A` on grid k (`CeilingCore.depth`).
* So the new stage `α − b_{m_A}` (`Leaf_jointlanding.limitLag`) is `S^{m_A − h(y)} y`, and by
  uniqueness of cores the new run length is `I = m_A − h(y) ≥ 1` ("a new run of
  length I > 0 ends at α, with I ≤ m_A").

The walk itself (the shift `Y → Y'`, "fixed lag resolves the first shift and the ensuing run",
and the equal-shift landing at `Y − b_K`) stays one named input, `FixedWalk`: `FixedTrace`
minus the derived conjunct. Nothing of Leaf_limitcell2 is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_fixedtrace
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
open Leaf_limitcell2 (XLowered FixedTrace ResetTrace)
noncomputable section

/-! ## The translate of an eligible limit stage is a proper successor -/

/-- **An eligible stage drops to a positive run.** If `α > 1` is
eligible (`α = y + 2 g_y`, `y` a limit) and every least grid of `α` is below `m`, then
`α − b_m = S^{m − h(y)} y` with `m − h(y) ≥ 1`. -/
theorem eligible_step {α : ℚ} {m : ℕ} (fα : IsFusible α) (one : 1 < α)
    (el : S3Core.Eligible α) (depth : ∀ e, LeastGrid α e → e < m) :
    ∃ y, Limit y ∧ 0 < m - hmax y ∧ α - bit m = Splits.sj y (m - hmax y) := by
  rcases el with h1 | ⟨y, ly, hα⟩
  · exact absurd h1 (ne_of_gt one)
  obtain ⟨n, hn, gn⟩ := EnxLimit.limit_grid y ly.1 (EnxLimit.leftLim_of_lim ly.1 ly.2.1 ly.2.2)
  obtain ⟨e, le⟩ := least_exists fα
  have em := depth e le
  have He : hmax y ≤ e := by
    by_contra! small
    have gα : EnxLimit.Grid α (hmax y - 1) := gUp le.1 (by omega)
    have gy : EnxLimit.Grid y (hmax y - 1) := gUp gn (by omega)
    have d := gSub gα gy
    have : α - y = 1 / 2 ^ ((hmax y - 1) + 1) := by
      rw [show hmax y - 1 + 1 = hmax y by omega, hα, ← Splits.two_gap]; ring
    rw [this] at d
    exact Splits.not_grid_half _ d
  refine ⟨y, ly, by omega, ?_⟩
  rw [Splits.sj_c, show hmax y + (m - hmax y) = m by omega, hα]

/-- **The new run is positive at an eligible moving core.** In the setting of
`Leaf_limitcell.LimitCell` (arm x a limit, `jx = 0`, its roof dropping one tick), if the
moving core is eligible, every new state at column k+1 has run length `I ≥ 1` on arm x. -/
theorem runEnd {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) {gy : ℕ} {R R1 : ℚ}
    (m : Mid P v x y k gy (k+1) R) (j0 : m.jx = 0) (el : S3Core.Eligible m.ex)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) : 1 ≤ m1.jx := by
  obtain ⟨A0, c0, hA0⟩ := Leaf_onemove.core_at data hk kl.le arms
  obtain ⟨A1, cm, hA1, hjm, hem, -⟩ := xcore m
  obtain ⟨A2, c2, hA2, hj2, -, -⟩ := xcore m1
  obtain ⟨-, -, -, hcore, hjj⟩ := CWSingle.cc_eq c0 cm (hA0.trans hA1.symm)
  have hj0 : c0.j = 0 := by rw [hjj, hjm, j0]
  have gA : EnxLimit.Grid A0 k := hA0 ▸ (CWStart.roof_spec x k).1
  have e2 : A2 = A0 - bit (k+1) := by rw [hA2, hA0]; linarith
  subst e2
  obtain ⟨a1, st, -, -⟩ := Leaf_jointlanding.limitLag gA c0 hj0 c2
  have s0 : c0.stage = c0.core := by rw [← c0.run, hj0]; simp [Splits.sj]
  have el0 : S3Core.Eligible c0.stage := by rw [s0, hcore, hem]; exact el
  obtain ⟨z, lz, pos, e⟩ := eligible_step c0.lag.1 a1 el0 c0.depth
  have u := S3Core.core_unique c2.limit lz (c2.run.trans (st.trans e))
  rw [← hj2, u.2]; omega

/-- **The zero-margin conjunct of `FixedTrace`, derived.** Under `Cond` with
`jx = 0`, either the moving margin is nonnegative, or it is −1 (zero before the increment) on
an eligible core, and then the new run length is positive. No fixed-lag assumption is used. -/
theorem runClause {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) {gy : ℕ} {R R1 : ℚ}
    (m : Mid P v x y k gy (k+1) R) (j0 : m.jx = 0)
    (cond : Cond m.jx m.jy m.mx m.my m.ex m.ey)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) : 0 ≤ m.mx ∨ 1 ≤ m1.jx := by
  by_cases h : 0 ≤ m.mx
  · exact Or.inl h
  · right
    rcases cond with h1 | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, el, -⟩
    · omega
    · exact absurd h2 h
    · exact absurd h2 h
    · exact runEnd data hk kl arms dx m j0 el m1

/-! ## The named input: the fixed-lag walk -/

/-- **Named input: the fixed-lag walk.** `Leaf_limitcell2.FixedTrace`
without its zero-margin conjunct (now `runClause`): from the visited cell, a trace to a cell
over the new projection with precision at least `K + 1 + I` ("the fixed limit mate gives at
least 1+I gains in precision"; at a zero margin "a limit of exact depth K, so the new precision
is at least K+2. The remaining steps give the same total bound") and at least one step (τ's
"additional elapsed step"). -/
def FixedWalk : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    m1.s = m.s → (m1.flip = m.flip ∨ m.s = 0) →
  ∃ (d kk' : ℕ), CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk') ∧
    m.K + 1 + m1.jx ≤ hmax ((m1.cA.core + m1.N) / 2) + 1 + kk' ∧ 1 ≤ d

/-! ## Main theorems -/

/-- **`Leaf_limitcell2.FixedTrace`, PROVED UNDER `FixedWalk`.** The zero-margin run end is
`runClause`. -/
theorem fixedTrace (w : FixedWalk) : FixedTrace := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hs hfl
  obtain ⟨d, kk', t, hK', hd⟩ := w data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl
  exact ⟨d, kk', t, hK', hd, runClause data hk kl arms dx m j0 cond m1⟩

/-- `Leaf_limitcell.LimitCell` from the fixed-lag walk and the resets. -/
theorem limitCell_cases (w : FixedWalk) (reset : ResetTrace) : Leaf_limitcell.LimitCell :=
  Leaf_limitcell2.limitCell_cases (fixedTrace w) reset

theorem oneMove (w : FixedWalk) (reset : ResetTrace) : CWDouble.OneMove :=
  Leaf_limitcell2.oneMove (fixedTrace w) reset

/-- **Walk** with `FixedTrace` replaced by `FixedWalk`. -/
theorem walk_leaves5 (iw : CWStart.InitialWalk) (w : FixedWalk) (reset : ResetTrace)
    (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  Leaf_limitcell2.walk_leaves5 iw (fixedTrace w) reset joint hd atL

#print axioms eligible_step
#print axioms runEnd
#print axioms runClause
#print axioms fixedTrace
#print axioms limitCell_cases
#print axioms oneMove
#print axioms walk_leaves5

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_fixedtrace

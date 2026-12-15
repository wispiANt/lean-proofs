-- `LeafLargerWitness`: `LeafResetGain`'s two open inputs, `LargerWitness` and
-- `AmpBand`, proved with no hypothesis.
module

public import Fusible.LeafResetGain
public import Fusible.S3Transport
public import Fusible.AmplifyExit

@[expose] public section

/-! **The dichotomy, derived.** The argument says that in a larger reset with an unchanged
witness the lag stays fixed, but it does not prove it. Here it is proved in a stronger,
witness-free form (`lag_iff_of_no_witness`): for `b ≤ a < c ≤ P` with no stage-b point in
`(a, c]`, `a` and `c` have the same threshold lag. The proof is one induction over the charts
of `T`.
* Below `b+1`, both lags are zero, since `b+1` is a stage-b point.
* Above it, the upper window edge of `a` is a stage-b bottom, so `c` lies in `a`'s window, where
  `T` is affine with slope 2. Stages pull back through the window (`window_iff`), so the empty
  gap maps to an empty gap.

So a lag change puts a stage-b witness `y` in `(a', α]` (`witness_of_lag_ne`). From it:
* `N(b,a') ≤ y ≤ α`, by First's minimality.
* `I = 0`. A nonempty run puts `α ≤ a' + 2g(a')`, by the clock bound `h(a')+I+1 ≤ m_A+1`.
  That interval holds only successors `S^j a'` and the run end, which has no left rank two
  (`S3Core.not_rank_two_iff`): "a nonempty run would end at a and contain no infinite witness
  even there".
* `α` has stage b, by rounding `y` up to the grid roof α on grid `m_A`
  (`S3Transport.stage_round_up_to_grid_roof`).

`AmpBand`:
* A lag change forces `s ≥ 1`: at `s = 0`, `a' < α < b+1` gives `s' = 0`.
* So `T^s α = T(T^{s-1} α)` with `T^{s-1} α ≥ b+1 ≥ 2`, and `AmplifyExit`'s `last_step` gives
  `≥ 15/8`.
* `b` is a limit core, and the only limit in `[1, 5/4)` is 1, since the rest of that interval is
  the run of 1. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_largerwitness
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
open Leaf_limitcell2 (XLowered mx_eq my_eq)
open S3Project (Projection Lag First)
noncomputable section

/-! ## Threshold lags across a gap with no witness -/

/-- Below `b+1` the threshold lag is zero. -/
theorem lag_low {b : OmegaBase} {x : ℚ} (h : x < b.val + 1) {s : ℕ} : Lag b x s ↔ s = 0 := by
  constructor
  · intro l
    rcases Nat.eq_zero_or_pos s with e | p
    · exact e
    · have := l.2 0 p
      simp only [Function.iterate_zero, id_eq] at this
      linarith
  · rintro rfl
    exact ⟨by simpa using h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- At or above `b+1` the lag is positive. -/
theorem lag_zero_high {b : OmegaBase} {x : ℚ} (h : b.val + 1 ≤ x) : ¬ Lag b x 0 := by
  intro l
  have := l.1
  simp only [Function.iterate_zero, id_eq] at this
  linarith

/-- At or above `b+1` the lag is one more than the lag of `T x`. -/
theorem lag_succ {b : OmegaBase} {x : ℚ} (h : b.val + 1 ≤ x) {t : ℕ} :
    Lag b x (t+1) ↔ Lag b (T x) t := by
  constructor
  · rintro ⟨l1, l2⟩
    refine ⟨by rwa [Function.iterate_succ_apply] at l1, fun i hi => ?_⟩
    have := l2 (i+1) (by omega)
    rwa [Function.iterate_succ_apply] at this
  · rintro ⟨l1, l2⟩
    refine ⟨by rwa [Function.iterate_succ_apply], fun i hi => ?_⟩
    cases i with
    | zero => simpa using h
    | succ j => rw [Function.iterate_succ_apply]; exact l2 j (by omega)

/-- **Equal lags without a witness (the dichotomy).** Under `IH P`, for `b ≤ a < c ≤ P`
with `a` occupied and no stage-b point in `(a, c]`, the threshold lags of `a` and `c` agree. -/
theorem lag_iff_of_no_witness {P : ℚ} (ih : IH P) (b : OmegaBase) (s : ℕ) :
    ∀ {a c : ℚ}, IsFusible a → b.val ≤ a → a < c → c ≤ P →
    (∀ y, a < y → y ≤ c → ¬ OrderedOmegaDerivative b y) → (Lag b a s ↔ Lag b c s) := by
  induction s with
  | zero =>
    intro a c fa ba ac cP none
    by_cases low : a < b.val + 1
    · have cl : c < b.val + 1 := by
        by_contra hc
        push Not at hc
        exact none _ low hc (orderedOmegaDerivative_translate b b.2.1 le_rfl)
      rw [lag_low low, lag_low cl]
    · push Not at low
      exact ⟨fun l => absurd l (lag_zero_high low),
        fun l => absurd l (lag_zero_high (low.trans ac.le))⟩
  | succ t ihs =>
    intro a c fa ba ac cP none
    by_cases low : a < b.val + 1
    · have cl : c < b.val + 1 := by
        by_contra hc
        push Not at hc
        exact none _ low hc (orderedOmegaDerivative_translate b b.2.1 le_rfl)
      rw [lag_low low, lag_low cl]
    push Not at low
    rw [lag_succ low, lag_succ (low.trans ac.le)]
    have a1 : 1 ≤ a := by linarith [b.2.2]
    have iv := strip_spec a1
    have fv : IsFusible (base a) := iv.1
    have lo : Theorem6.edge (base a) (idx a) ≤ a := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.1
    have hi : a < Theorem6.edge (base a) (idx a + 1) := by
      simpa [Theorem6.edge, Theorem6.S, add_sub_cancel_left] using iv.2.2.2.2.2
    have bv : b.val ≤ base a := (base_spec a1).2.2 _ b.2.1 (by linarith)
    -- the upper edge is a stage-b bottom, so c stays in a's window
    have cE : c < Theorem6.edge (base a) (idx a + 1) := by
      by_contra hc
      push Not at hc
      exact none _ hi hc (orderedOmegaDerivative_bottom b (idx a + 1) fv bv)
    have iva := Theorem6.iv_of_edges fv lo hi
    have ivc := Theorem6.iv_of_edges fv (lo.trans ac.le) cE
    have Ta : T a = ref a (base a) (idx a) := T_eq iva
    have Tc : T c = ref c (base a) (idx a) := T_eq ivc
    have aff : ∀ z, ref z (base a) (idx a) = ref a (base a) (idx a) + 2 * (z - a) := fun z => by
      unfold ref partner; ring
    have TcTa : T c = T a + 2 * (c - a) := by rw [Tc, Ta]; exact aff c
    have good := ih a fa (ac.trans_le cP) (base a) _ (idx a) iva
    have fTa : IsFusible (T a) := by rw [Ta]; exact good.1
    -- T a lies above the base, hence above b
    have bTa : b.val ≤ T a := by
      have tl := Leaf_amplifyexit.T_lower a1
      have g : gapOf (base a) ≤ 1/2 := by
        have p : (2:ℚ) ≤ 2 ^ (hmax (base a) + 1) := by
          calc (2:ℚ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (hmax (base a) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        show (1:ℚ) / 2 ^ (hmax (base a) + 1) ≤ 1/2
        exact one_div_le_one_div_of_le (by norm_num) p
      linarith
    have TcP : T c ≤ P := ((T_lt (show (1:ℚ) ≤ c by linarith)).le).trans cP
    -- the empty gap pulls back through the window
    have none' : ∀ y, T a < y → y ≤ T c → ¬ OrderedOmegaDerivative b y := by
      intro y ly hy w
      have az : a < a + (y - T a) / 2 := by linarith
      have zc : a + (y - T a) / 2 ≤ c := by linarith
      have rz : ref (a + (y - T a) / 2) (base a) (idx a) = y := by
        rw [aff, ← Ta]; ring
      have wz := (orderedOmegaDerivative_window_iff b ih fv (lo.trans_lt az) (zc.trans_lt cE)
        (zc.trans cP)).mpr (by rw [rz]; exact w)
      exact none _ az zc wz
    exact ihs fTa bTa (by linarith) TcP none'

/-- **A lag change forces a witness.** If `a < c` have different threshold lags, some stage-b
point lies in `(a, c]`. -/
theorem witness_of_lag_ne {P : ℚ} (ih : IH P) (b : OmegaBase) {a c : ℚ} {s s' : ℕ}
    (fa : IsFusible a) (ba : b.val ≤ a) (ac : a < c) (cP : c ≤ P)
    (la : Lag b a s') (lc : Lag b c s) (ne : s' ≠ s) :
    ∃ y, a < y ∧ y ≤ c ∧ OrderedOmegaDerivative b y := by
  by_contra h
  push Not at h
  exact ne (S3Project.Lag.unique ((lag_iff_of_no_witness ih b s' fa ba ac cP h).mp la) lc)

/-! ## A nonempty run holds no infinite point -/

/-- **The run of a limit holds no infinite point, even at its end**. No point of
infinite left rank lies in `(a, a + 2g(a)]`. Below the end, the fusibles are `S^j a`
(successors); the end `a + 2g(a)` has no left rank two. -/
theorem no_rank_in_run {a y : ℚ} (la : Limit a) (one : 1 ≤ a) (ay : a < y)
    (yr : y ≤ a + 2 * gapOf a) (r : InfiniteLeftRank y) : False := by
  rcases yr.lt_or_eq with lt | eq
  · have lt' : y < a + 1 / 2 ^ hmax a := by rw [← two_gapOf]; exact lt
    obtain ⟨j, ej, -⟩ := run_char la.1 (r 0).fusible ay.le lt'
    cases j with
    | zero =>
      have : y = a := by rw [ej]; norm_num
      linarith
    | succ j =>
      have e : y = Splits.sj a (j+1) := ej
      exact HasLeftRank.no_succ (r 1) (by rw [e]; exact Theorem6.run_point_succ' la.1 j)
  · have ly : Limit y := by rw [eq]; exact SE1.runlim_ns la.1
    exact (S3Core.not_rank_two_iff ly (by have := gapOf_pos a; linarith)).mpr ⟨a, la, eq⟩ (r 2)

/-- The limits in `[1, 5/4)`: only 1 (the rest is the run of 1). -/
theorem limit_band {b : ℚ} (lb : Limit b) (one : 1 ≤ b) : b = 1 ∨ 5/4 ≤ b := by
  by_contra h
  push Not at h
  obtain ⟨ne1, lt⟩ := h
  have g1 : (1:ℚ) / 2 ^ hmax (1:ℚ) = 1/4 := by rw [← two_gapOf, R2.gapOf_one]; norm_num
  obtain ⟨j, ej, -⟩ := run_char R2.one_fus lb.1 one (by rw [g1]; linarith)
  cases j with
  | zero => exact ne1 (by rw [ej]; norm_num)
  | succ j =>
    have e : b = Splits.sj 1 (j+1) := ej
    exact lb.2.2 (by rw [e]; exact Theorem6.run_point_succ' R2.one_fus j)

/-! ## The reset setting -/

/-- The common facts of the larger reset: the base is kept, the new core a' is below α with
`S^I a' = α − b_{m_A}`, both lags are for the same base, and α is on grid `m_A` below P. -/
theorem setting {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    {gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R) (m1 : Mid P v x y (k+1) gy (k+1) R1)
    (low : XLowered m m1) (hm : m.flip = false) (hm1 : m1.flip = false) :
    baseOf m1.cB = baseOf m.cB ∧ m1.jx = m1.cA.j ∧
    Splits.sj m1.cA.core m1.cA.j = m.cA.core - bit (clx m - 1) ∧
    m1.cA.core < m.cA.core ∧ m.cA.core + 1 ≤ P ∧
    EnxLimit.Grid m.cA.core (clx m - 1) ∧
    S3Core.clock (k+1) m1.cA.p m1.cA.i = clx m := by
  obtain ⟨-, -, gα⟩ := Leaf_resetgain.old_clock data hk kl arms m
  obtain ⟨aP, -⟩ := Leaf_resetgain.mid_N_le data m
  obtain ⟨-, ey⟩ := CWDouble.y_stable m m1
  obtain ⟨-, -, -, -, ea, eb⟩ := Mid.arms_false m hm
  obtain ⟨-, -, hj1, -, ea1, eb1⟩ := Mid.arms_false m1 hm1
  have bb : baseOf m1.cB = baseOf m.cB :=
    Subtype.ext (show m1.cB.core = m.cB.core by rw [← eb1, ← eb, ey])
  have nx := low.2.1
  rw [ea1, hj1, ea] at nx
  have below : m1.cA.core < m.cA.core := by
    have := S3Core.sj_ge m1.cA.core m1.cA.j
    have := bit_pos (clx m - 1)
    linarith
  have cl : S3Core.clock (k+1) m1.cA.p m1.cA.i = clx m := by
    rw [← low.2.2]; unfold clx; rw [hm1]; rfl
  rw [ea] at gα
  exact ⟨bb, hj1, nx, below, aP, gUp gα (by omega), cl⟩

/-! ## The two inputs of `LeafResetGain` -/

/-- **`Leaf_resetgain.LargerWitness`, proved.** In a larger reset
with a changed lag: `I = 0`, `N(b,a') ≤ α`, and α has stage at least b. -/
theorem largerWitness : Leaf_resetgain.LargerWitness := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hm hm1 sne
  have ih := data.ih
  obtain ⟨bb, hj1, nx, below, aP, gα, cl⟩ := setting data hk kl arms m m1 low hm hm1
  have ba : (baseOf m1.cB).val ≤ m1.cA.core := Leaf_resetgain.base_le m1.proj
  have lagα : Lag (baseOf m1.cB) m.cA.core m.s := by rw [bb]; exact m.proj.1
  obtain ⟨w, aw, wα, sw⟩ := witness_of_lag_ne ih (baseOf m1.cB) m1.cA.limit.1 ba below
    (by linarith) m1.proj.1 lagα sne
  -- I = 0: a nonempty run ends at or above α and holds no infinite point
  have I0 : m1.cA.j = 0 := by
    by_contra hI
    have rc := m1.cA.run_clock (Nat.pos_of_ne_zero hI)
    rw [cl] at rc
    have e := Splits.sj_c m1.cA.core m1.cA.j
    have bl : bit (clx m - 1) ≤ 1 / 2 ^ (hmax m1.cA.core + m1.cA.j) := Theorem6.bit_le (by omega)
    have top : m.cA.core ≤ m1.cA.core + 2 * gapOf m1.cA.core := by linarith
    exact no_rank_in_run m1.cA.limit (WalkAdapter.core_one m1.cA) aw (wα.trans top) sw.infinite
  have a' : m1.cA.core = m.cA.core - bit (clx m - 1) := by
    rw [← nx, I0]; simp [Splits.sj]
  refine ⟨by rw [hj1]; exact I0, (m1.proj.2.1.2.2 w aw sw).trans wα, ?_⟩
  exact S3Transport.stage_round_up_to_grid_roof ih (baseOf m1.cB) gα (by linarith)
    (by rw [← a']; exact aw) wα sw

/-- **`Leaf_resetgain.AmpBand`, proved.** A lag change forces `s ≥ 1`, so
`T^s α` is a last step from `T^{s-1} α ≥ b+1 ≥ 2`, which lands at `≥ 15/8` (`AmplifyExit`'s
`last_step`). The base is a limit core, so it is 1 or at least 5/4. -/
theorem ampBand : Leaf_resetgain.AmpBand := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hm hm1 sne
  obtain ⟨bb, -, -, below, -, -, -⟩ := setting data hk kl arms m m1 low hm hm1
  have lag1 : Lag (baseOf m.cB) m1.cA.core m1.s := by rw [← bb]; exact m1.proj.1
  have lagα := m.proj.1
  refine ⟨?_, limit_band m.cB.limit (WalkAdapter.core_one m.cB)⟩
  have s1 : 1 ≤ m.s := by
    by_contra h0
    have s0 : m.s = 0 := by omega
    have αlow : m.cA.core < (baseOf m.cB).val + 1 := by
      have := lagα.1
      rw [s0] at this
      simpa using this
    have l0 : m1.s = 0 := (lag_low (below.trans αlow)).mp lag1
    exact sne (by rw [l0, s0])
  obtain ⟨t, ht⟩ : ∃ t, m.s = t + 1 := ⟨m.s - 1, by omega⟩
  rw [ht, Function.iterate_succ_apply']
  apply Leaf_amplifyexit.last_step
  have := lagα.2 t (by omega)
  have := (baseOf m.cB).2.2
  linarith

/-! ## Built into the consumers -/

/-- `LeafResetSplit`'s `ResetGain`, now with no hypothesis. -/
theorem resetGain : Leaf_resetsplit.ResetGain :=
  Leaf_resetgain.resetGain largerWitness ampBand

/-- `LeafResetSplit`'s `ResetTraceSplit`. -/
theorem resetSplit : Leaf_resetsplit.ResetTraceSplit :=
  Leaf_resetgain.resetSplit largerWitness ampBand

/-- `Leaf_limitsplit.LimitCellSplit` from `LeafLimitCell2`'s `FixedTrace`. -/
theorem limitCellSplit (fixed : Leaf_limitcell2.FixedTrace) : Leaf_limitsplit.LimitCellSplit :=
  Leaf_resetgain.limitCellSplit fixed largerWitness ampBand

/-- **Walk**, with the reset inputs discharged. -/
theorem walk_leaves (iw : CWStart.InitialWalk) (fixed : Leaf_limitcell2.FixedTrace)
    (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  Leaf_resetgain.walk_leaves iw fixed largerWitness ampBand joint hd atL

#print axioms lag_low
#print axioms lag_zero_high
#print axioms lag_succ
#print axioms lag_iff_of_no_witness
#print axioms witness_of_lag_ne
#print axioms no_rank_in_run
#print axioms limit_band
#print axioms setting
#print axioms largerWitness
#print axioms ampBand
#print axioms resetGain
#print axioms resetSplit
#print axioms limitCellSplit
#print axioms walk_leaves

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_largerwitness

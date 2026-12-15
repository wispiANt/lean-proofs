-- `LeafJointThreeShifts`: case 3 of the joint trace, `Leaf_jointtrace.ThreeShifts`
module

public import Fusible.LeafJointTrace

@[expose] public section

/-! **Case 3 of the joint trace: the three shifts.** Neither reset applies. The argument
 has three parts, and this module splits `ThreeShifts` along them:

1. **The lag on the rectangle**. Across a crossing both lags are zero:
   the old one by `Leaf_jointtrace.crossed_lag`, the new one here (`crossed_new_lag`). Without a
   crossing the lag is kept: the named input `RectLag`.
2. **The rank-two landing**. PROVED here (`landing`). The
   first actual step from the visited cell over Y at precision K is the departure to
   `cellR (Y − b_K) 0` (the "actual next base"; `three_shifts` checks that the three shifts add
   to `b_K` in all three clock cases). Both old cores are limits, so Y has left rank two
   (`S3Link.two_mates_gain`: descent, strict lift, rank addition), and the departure has height
   at least K+1, i.e. landing precision at least K+2.
3. **Removing both runs**. From the landing to the new projection with
   the counts: the named input `RunRemoval`. `runRemoval_of` shows it asks nothing
   beyond `ThreeShifts` (given `ShortRun`), because every trace from the visited cell takes the
   landing step first.

`threeShifts : RectLag → RunRemoval → ThreeShifts` composes them. Nothing is restated: `State`,
`Frame`, `Setup`, `Smaller`, `Larger`, `Runs`, `Kept`, `Crossed`, `Lowered`, `ShortRun` and
`ThreeShifts` are imported. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointthreeshifts
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open Leaf_jointlanding (Lowered)
open Leaf_jointtrace (Kept Crossed Runs Setup Smaller Larger ThreeShifts ShortRun)
noncomputable section

/-! ## Small facts about ceiling cores and the projection -/

/-- A core is at most its stage. -/
theorem core_le_stage {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) : c.core ≤ c.stage := by
  have h := S3Core.sj_ge c.core c.j; rwa [c.run] at h

/-- A stage lies below its core plus `2^(−h(core))` (the run end). -/
theorem stage_le_core {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    c.stage ≤ c.core + 1 / 2 ^ hmax c.core := by
  have e := Splits.sj_eq c.core c.j
  rw [c.run] at e
  have : (0:ℚ) ≤ 1 / 2 ^ hmax c.core / 2 ^ c.j := by positivity
  linarith

/-- A limit has height at least two (`R2.limit_ge_one`, `R2.three_le_hmax`, `h(1) = 2`). -/
theorem two_le_h {z : ℚ} (lz : Limit z) : 2 ≤ hmax z := by
  have z1 := R2.limit_ge_one lz.1 lz.2.1 lz.2.2
  rcases z1.eq_or_lt with e | lt
  · have : hmax z = 2 := by rw [← e]; exact R2.hmax_one_eq
    omega
  · have := R2.three_le_hmax lz.1 lz.2.1 lz.2.2 lt; omega

/-- A clock is positive (`depth`: the stage's least grid is below it), so `b_m ≤ 1/2`. -/
theorem bit_clock_le {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    bit (S3Core.clock k c.p c.i) ≤ 1 / 2 := by
  obtain ⟨e, le⟩ := StrictCharts.least_exists c.lag.1
  have h := c.depth e le
  have two : (2:ℚ) ≤ 2 ^ S3Core.clock k c.p c.i := by
    calc (2:ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ S3Core.clock k c.p c.i := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [ColumnWalkCore.bit_eq]
  exact one_div_le_one_div_of_le (by norm_num) two

/-- The first witness of (10) is within one of the larger core: `N − a = (b+1−x)/2^s ≤ 1`.
Hence `N ≤ v + 1 ≤ P` for a walk state. -/
theorem N_le {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {R : ℚ} (st : State P v X V H k R) : st.N ≤ P := by
  obtain ⟨⟨lt, -⟩, -, -, bx, hN, -⟩ := st.proj
  have p1 : (1:ℚ) ≤ 2 ^ st.s := one_le_pow₀ (by norm_num)
  have nn : (0:ℚ) ≤ (baseOf st.cB).val + 1 - T^[st.s] st.cA.core := by linarith
  have q : ((baseOf st.cB).val + 1 - T^[st.s] st.cA.core) / 2 ^ st.s ≤
      (baseOf st.cB).val + 1 - T^[st.s] st.cA.core := div_le_self nn p1
  have := core_le_stage st.cA
  have := st.cA.stage_le
  have := data.cut
  linarith

/-! ## Part 1: the lag on the rectangle -/

/-- **Across a crossing the new lag is zero ("Across a crossing it is legal throughout").** The new larger core is at most the old smaller stage `β ≤ α`. The new smaller
stage is `α − b_{m_A} ≥ α − 1/2`, and it lies within `2^(−h) ≤ 1/4` of its core. So the new cores
are within one and the threshold lag (10) is zero. -/
theorem crossed_new_lag {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (fr : CWStart.Frame P v X V H (k+1)) (cr : Crossed st fr) : fr.s = 0 := by
  obtain ⟨⟨-, hB', -, -⟩, ⟨-, hA', -, -⟩⟩ := cr
  have o := st.order
  have aa := core_le_stage fr.cA
  have bb := stage_le_core fr.cB
  have h2 := two_le_h fr.cB.limit
  have q : (1:ℚ) / 2 ^ hmax fr.cB.core ≤ 1 / 4 := by
    have : (4:ℚ) ≤ 2 ^ hmax fr.cB.core := by
      calc (4:ℚ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ hmax fr.cB.core := pow_le_pow_right₀ (by norm_num) h2
    exact one_div_le_one_div_of_le (by norm_num) this
  have mA := bit_clock_le st.cA
  have mB := bit_pos (S3Core.clock k st.cB.p st.cB.i)
  have lt : fr.cA.core < (baseOf fr.cB).val + 1 := by
    show fr.cA.core < fr.cB.core + 1
    linarith
  have lag0 : S3Project.Lag (baseOf fr.cB) fr.cA.core 0 :=
    ⟨by simpa using lt, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  exact S3Project.Lag.unique fr.proj.1 lag0

/-- **Named input: the lag is kept without a crossing.** In case 3
with the order kept: "the final witness above a stays above a for all intermediate smaller
stages, and monotonicity keeps their lag at a constant. Changing the larger argument below that
witness keeps the lag." -/
def RectLag : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → ¬ Larger st fr → Kept st fr → fr.s = st.s

/-- **The lag is kept in case 3, in either order of the new frame.** Kept order:
`RectLag`. Crossing: both lags are zero (`crossed_lag`, `crossed_new_lag`). -/
theorem lag_kept (rl : RectLag) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) {Y : ℚ} {kk : ℕ}
    (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1))
    (S : Setup data st fr) (n1 : ¬ Smaller st fr) (n2 : ¬ Larger st fr) : fr.s = st.s := by
  rcases S.low with kp | cr
  · exact rl data st fr S n1 n2 kp
  · rw [crossed_new_lag st fr cr, Leaf_jointtrace.crossed_lag st fr S.ja S.jb cr]

/-! ## Part 2: the rank-two landing -/

/-- **The three shifts add to `b_K`.** Lowering the larger stage by
`b_{m_A}` with N fixed moves Y by `b_{m_A+1}` (`S3Amplify.shift_larger`); lowering the smaller
by `b_{m_B}` with s and x fixed moves Y by `b_{s+m_B+1}` (`S3Amplify.shift_smaller`). At double
equality these are two half ticks `b_{K+1}`. In a short case one of them is a quarter `b_{K+2}`,
and the short side's predecessor adds the missing `b_{K+2}`. Each sum is `b_K`. -/
theorem three_shifts {K mA mB s : ℕ} :
    (mA = K → s + mB = K → bit (mA+1) + bit (s+mB+1) = bit K) ∧
    (mA = K + 1 → s + mB = K → bit (mA+1) + bit (s+mB+1) + bit (K+2) = bit K) ∧
    (mA = K → s + mB = K + 1 → bit (mA+1) + bit (s+mB+1) + bit (K+2) = bit K) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> rw [h2, h1] <;>
    simp only [ColumnWalkCore.bit_eq, pow_add, pow_one] <;> field_simp <;> ring

/-- The displacement formulas on the rectangle in one line: lowering the larger
argument by `Δa` with N fixed (`S3Amplify.shift_larger`) and moving N by `Δb/2^s` (the smaller
lowered by `Δb` with s and x fixed, `S3Amplify.shift_smaller`) moves `Y = (a+N)/2` by
`Δa/2 + Δb/2^(s+1)`. With `Δa = b_{m_A}`, `Δb = b_{m_B}` this is `b_{m_A+1} + b_{s+m_B+1}`. -/
theorem displaced (a N Δa Δb : ℚ) (s : ℕ) :
    ((a - Δa) + (N - Δb / 2^s)) / 2 = (a + N) / 2 - Δa / 2 - Δb / 2^(s+1) := by
  rw [pow_succ]; field_simp; ring

/-- **The rank-two landing ("Since Y has rank at least two the landing precision
is at least K+2"; "The old midpoint has rank ≥ 2 because both old cores are
limits").** In the joint case both old cores are limits (`j_A = j_B = 0`). The first actual
step from the visited cell over Y at precision `K = h(Y)+1+kk` is the departure to
`cellR (Y − b_K) 0` (`Distance.cell_lim_step`), the actual next base. Y has left rank two
(`S3Link.two_mates_gain`: descent, strict lift and rank addition), so the departure
has height at least K+1, i.e. the landing precision is at least K+2. -/
theorem landing {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (hY : st.Y = Y)
    (hK : st.K = hmax Y + 1 + kk) :
    CellTrace 2 (cellR Y kk) 1 (cellR (Y - bit st.K) 0) ∧
      st.K + 2 ≤ hmax (Y - bit st.K) + 1 + 0 := by
  have hY' : (st.cA.core + st.N) / 2 = Y := hY
  have fY : IsFusible Y := by rw [← hY']; exact st.proj.2.2.2.2.2.1
  have gY : EnxLimit.Grid ((st.cA.core + st.N) / 2) (hmax Y + kk) := by
    rw [hY']; exact Splits.gridF fY (by omega)
  obtain ⟨-, hL⟩ := S3Link.two_mates_gain data.ih st.cA.limit.1 st.proj (N_le data st)
    (Or.inl ⟨st.cA.limit, st.cB.limit⟩) gY
  rw [hY'] at hL
  have eK : bit st.K = bit (hmax Y + kk + 1) := by rw [hK, show hmax Y + 1 + kk = hmax Y + kk + 1 by omega]
  rw [eK]
  refine ⟨?_, by omega⟩
  have step := Distance.cell_lim_step fY kk
  have floor : (2:ℚ) ≤ cellR Y kk := by
    have a1 := WalkAdapter.core_one st.cA
    have aN := st.proj.2.1.1
    have Y1 : 1 ≤ Y := by rw [← hY']; linarith
    have g0 := gapOf_pos Y
    have h := div_le_self g0.le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^kk)
    unfold cellR
    linarith
  exact .step floor (by rw [step]; exact .nil _)

/-- The first step of a trace with at least one step. -/
theorem trace_succ {f x z : ℚ} {d : ℕ} (t : CellTrace f x (d+1) z) :
    f ≤ x ∧ CellTrace f (T x) d z := by
  generalize hd : d + 1 = e at t
  cases t with
  | nil => exact absurd hd (by omega)
  | @step _ d₂ _ h t' =>
    obtain rfl : d = d₂ := by omega
    exact ⟨h, t'⟩

/-! ## Part 3: removing both runs -/

/-- **Named input: removing both runs from the landing ("This resolves all remaining
steps. Removing both runs in both orders gives …"; "There remain u₁−1 and u₂ removals.
Use both orders with a fixed limit on the second run").** In case 3, from the landing
`cellR (Y − b_K) 0` (`landing`) to the cell over the new projection, with the new run lengths
I, J read by arm (`Runs`): in double equality precision at least `K+2+max(I,J)` and at least
`I+J` steps; with a short side the short run counts one less (its first lowered stage is a
successor, whose predecessor was used in the landing): `K+2+max(I−1,J)` and `(I−1)+J` steps if
A is short, `K+2+max(J−1,I)` and `I+(J−1)` if B is short. With the landing's one step these are
the totals `1+I+J` and `1+(u₁−1)+u₂`. -/
def RunRemoval : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → ¬ Larger st fr →
    ∃ (I J dR kk' : ℕ), Runs st fr I J ∧
      CellTrace 2 (cellR (Y - bit st.K) 0) dR (cellR fr.Y kk') ∧
      (st.mA = st.K → st.s + st.mB = st.K →
        st.K + 2 + max I J ≤ hmax fr.Y + 1 + kk' ∧ I + J ≤ dR) ∧
      (st.mA = st.K + 1 →
        st.K + 2 + max (I - 1) J ≤ hmax fr.Y + 1 + kk' ∧ (I - 1) + J ≤ dR) ∧
      (st.s + st.mB = st.K + 1 →
        st.K + 2 + max (J - 1) I ≤ hmax fr.Y + 1 + kk' ∧ I + (J - 1) ≤ dR)

/-! ## The three shifts -/

/-- **`Leaf_jointtrace.ThreeShifts`, PROVED UNDER `RectLag` and
`RunRemoval`.** The landing (proved) takes one step to `cellR (Y − b_K) 0`; the run removal
continues to the new projection. The lag is kept in both orders (`lag_kept`). The counts add:
`1 + (I+J)` steps in double equality, `1 + ((I−1)+J) ≥ I+J` in the short case. -/
theorem threeShifts (rl : RectLag) (rr : RunRemoval) : ThreeShifts := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2
  obtain ⟨I, J, dR, kk', runs, tR, c1, c2, c3⟩ := rr data st fr S n1 n2
  obtain ⟨tL, -⟩ := landing data st S.hY S.hK
  refine ⟨I, J, 1 + dR, kk', runs, lag_kept rl data st fr S n1 n2, tL.append tR,
    fun h1 h2 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨e1, e2⟩ := c1 h1 h2; exact ⟨e1, by omega⟩
  · obtain ⟨e1, e2⟩ := c2 h1; exact ⟨e1, by omega⟩
  · obtain ⟨e1, e2⟩ := c3 h2; exact ⟨e1, by omega⟩

/-- `RectLag` asks nothing beyond `ThreeShifts`. -/
theorem rectLag_of (h3 : ThreeShifts) : RectLag := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2 _
  obtain ⟨-, -, -, -, -, hs, -⟩ := h3 data st fr S n1 n2
  exact hs

/-- **`RunRemoval` asks nothing beyond `ThreeShifts` (with `ShortRun`).** Any trace from the
visited cell with at least one step takes the landing step first. The step count is at least
one: in double equality by the count `1+I+J`, and in a short case because the short side's
new run is positive (`ShortRun`; the short core is eligible by `joint_clocks`). -/
theorem runRemoval_of (h3 : ThreeShifts) (sr : ShortRun) : RunRemoval := by
  intro P v X V r n D l H k data Y kk st fr S n1 n2
  obtain ⟨I, J, d, kk', runs, -, t, c1, c2, c3⟩ := h3 data st fr S n1 n2
  -- the short side's new run is positive
  have pos : (st.mA = st.K + 1 → 0 < I) ∧ (st.s + st.mB = st.K + 1 → 0 < J) := by
    have cl := Leaf_jointmove.joint_clocks st S.lv S.ja S.jb S.a0 S.b0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, -, el⟩ : st.mA = st.K + 1 ∧ st.s + st.mB = st.K ∧
          S3Core.Eligible st.cA.core := by
        rcases cl with c | c | c
        · exact absurd c.1 (by omega)
        · exact c
        · exact absurd c.1 (by omega)
      rcases runs with ⟨⟨LA, -⟩, hI, -⟩ | ⟨⟨LA, -⟩, hI, -⟩
      · rw [hI]; exact sr st.cA fr.cA S.ja el LA
      · rw [hI]; exact sr st.cA fr.cB S.ja el LA
    · obtain ⟨-, -, el⟩ : st.mA = st.K ∧ st.s + st.mB = st.K + 1 ∧
          S3Core.Eligible st.cB.core := by
        rcases cl with c | c | c
        · exact absurd c.2 (by omega)
        · exact absurd c.2.1 (by omega)
        · exact c
      rcases runs with ⟨⟨-, LB⟩, -, hJ⟩ | ⟨⟨-, LB⟩, -, hJ⟩
      · rw [hJ]; exact sr st.cB fr.cB S.jb el LB
      · rw [hJ]; exact sr st.cB fr.cA S.jb el LB
  have cl := Leaf_jointtrace.clocks S
  have d1 : 1 ≤ d := by
    rcases cl with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
    · have := (c1 h1 h2).2; omega
    · have := (c2 h1).2; have := pos.1 h1; omega
    · have := (c3 h2).2; have := pos.2 h2; omega
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have fY : IsFusible Y := by
    have hY' : (st.cA.core + st.N) / 2 = Y := S.hY
    rw [← hY']; exact st.proj.2.2.2.2.2.1
  have eK : bit st.K = bit (hmax Y + kk + 1) := by
    rw [S.hK, show hmax Y + 1 + kk = hmax Y + kk + 1 by omega]
  obtain ⟨-, t'⟩ := trace_succ t
  rw [Distance.cell_lim_step fY kk, ← eK] at t'
  refine ⟨I, J, d', kk', runs, t', fun h1 h2 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨e1, e2⟩ := c1 h1 h2; exact ⟨e1, by omega⟩
  · obtain ⟨e1, e2⟩ := c2 h1; exact ⟨e1, by omega⟩
  · obtain ⟨e1, e2⟩ := c3 h2; exact ⟨e1, by omega⟩

/-- **`Leaf_jointtrace.ThreeShifts` is equivalent to `RunRemoval` given `RectLag`** (and
`ShortRun` for the converse): the split loses nothing. -/
theorem threeShifts_iff (rl : RectLag) (sr : ShortRun) : ThreeShifts ↔ RunRemoval :=
  ⟨fun h3 => runRemoval_of h3 sr, fun rr => threeShifts rl rr⟩

/-- **`Leaf_jointlanding.JointTrace`** with case 3 split here. -/
theorem jointTrace (h1 : Leaf_jointtrace.SmallerFirst) (amp : Leaf_jointtrace.PairAmp)
    (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun) (sr : ShortRun)
    (rl : RectLag) (rr : RunRemoval) : Leaf_jointlanding.JointTrace :=
  Leaf_jointtrace.jointTrace h1 amp wit nr sr (threeShifts rl rr)

/-- **`CWDouble.JointMove`** with case 3 split here. -/
theorem jointMove (h1 : Leaf_jointtrace.SmallerFirst) (amp : Leaf_jointtrace.PairAmp)
    (wit : Leaf_jointtrace.Witness) (nr : Leaf_jointtrace.NoRun) (sr : ShortRun)
    (rl : RectLag) (rr : RunRemoval) : CWDouble.JointMove :=
  Leaf_jointtrace.jointMove h1 amp wit nr sr (threeShifts rl rr)

#print axioms core_le_stage
#print axioms stage_le_core
#print axioms two_le_h
#print axioms bit_clock_le
#print axioms N_le
#print axioms crossed_new_lag
#print axioms lag_kept
#print axioms three_shifts
#print axioms displaced
#print axioms landing
#print axioms trace_succ
#print axioms threeShifts
#print axioms rectLag_of
#print axioms runRemoval_of
#print axioms threeShifts_iff
#print axioms jointTrace
#print axioms jointMove

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointthreeshifts

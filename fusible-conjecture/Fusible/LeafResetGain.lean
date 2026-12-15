-- `LeafResetGain`: `LeafResetSplit`'s `ResetGain` (the reset gains, as
-- used), PROVED UNDER the larger reset's witness facts and amplification band.
module

public import Fusible.LeafResetSplit
public import Fusible.LeafSmallEdge
public import Fusible.Translate
public import Fusible.BottomTransport
public import Fusible.LeafJointThreeShifts

@[expose] public section

/-! `Leaf_resetsplit.ResetGain` asks, in the reset setting of one limit change of arm x (the lag
changed, or the order flipped at positive lag), for a trace to the new projection whose precision
meets `Gain`: the larger reset (x larger before and after, `I = 0`) or the smaller reset (x smaller
before and after). This module proves it.

* **The order is kept** (`flip_kept`). A flip from larger to smaller makes both lags
  zero (the cores end within one), which is the fixed-lag case, not a reset. A flip from smaller to
  larger is impossible: the lowered stage stays below the other one.
* **A smaller reset raises the lag** (`smaller_lag`). The new base is below the old one,
  so the threshold lag of (10) can only grow, and in the reset setting it changes.
* **Smaller reset** (smaller branch of `resetGain`): every input is proved, by `LeafSmallEdge`'s
  `next_edge_gap`, `new_mid_grid`, `lag_le_height` and `reset_smaller_gap` at the old projection,
  and S3Link's `markLift`. `s ≤ K` and the depth fit come from `Cond`.
* **Larger reset** (larger branch of `resetGain`): `BottomTransport.transport` from the old core α
  on the grid `m_A = clx − 1` (the clock before the delayed increment), and
  `Translate.amplify_priced` to α. The guard `L' ≥ ν(b)+1` and `m_A ≤ K` come from `Cond`.
  `ofLargerGen` is `LeafResetSplit`'s `ofLarger` without `s ≤ K`; it covers the exceptional `s = K+1`.
  The proof assumes `LargerWitness` and `AmpBand`.

Nothing of `LeafResetSplit`, `LeafLimitCell2`, `LeafSmallEdge`, S3Link, Translate or BottomTransport is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetgain
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
open Leaf_limitcell2 (XLowered mx_eq my_eq)
open Leaf_resetsplit (Gain ResetGain)
open S3Project (Projection Lag First)
open S3Amplify (up MarkLift BottomPrice Transport)
noncomputable section

/-! ## Small facts -/

/-- Each arm's stage is `S^j` of its core (`run`), named by arm. -/
theorem arm_stages {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ} (m : Mid P v x y gx gy c R) :
    (m.flip = false → Splits.sj m.ex m.jx = m.cA.stage ∧ Splits.sj m.ey m.jy = m.cB.stage) ∧
    (m.flip = true → Splits.sj m.ex m.jx = m.cB.stage ∧ Splits.sj m.ey m.jy = m.cA.stage) := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨-, -, h3, h4, h5, h6⟩ := Mid.arms_false m hf
    rw [h3, h4, h5, h6]; exact ⟨m.cA.run, m.cB.run⟩
  · obtain ⟨-, -, h3, h4, h5, h6⟩ := Mid.arms_true m hf
    rw [h3, h4, h5, h6]; exact ⟨m.cB.run, m.cA.run⟩

/-- A stage lies within a quarter above its core (`stage_le_core`, `h(core) ≥ 2`). -/
theorem stage_quarter {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    c.stage ≤ c.core + 1/4 := by
  have h := Leaf_jointthreeshifts.stage_le_core c
  have h2 := Leaf_jointthreeshifts.two_le_h c.limit
  have : (4:ℚ) ≤ 2 ^ hmax c.core := by
    calc (4:ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ hmax c.core := pow_le_pow_right₀ (by norm_num) h2
  have q : (1:ℚ) / 2 ^ hmax c.core ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) this
  linarith

/-- **The moving arm's clock before the increment**. Arm x's core at column k has
clock `clx m − 1 ≥ 1`, so `b_{m_A} ≤ 1/2`, and the old core lies on grid `clx m − 2`. -/
theorem old_clock {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    {gy : ℕ} {R : ℚ} (m : Mid P v x y k gy (k+1) R) :
    2 ≤ clx m ∧ bit (clx m - 1) ≤ 1/2 ∧ EnxLimit.Grid m.ex (clx m - 2) := by
  obtain ⟨A0, c0, hA0⟩ := Leaf_onemove.core_at data hk kl.le arms
  obtain ⟨A1, cm, hA1, -, hem, hcm⟩ := xcore m
  obtain ⟨hp, -, hi, hcore, -⟩ := CWSingle.cc_eq c0 cm (hA0.trans hA1.symm)
  have lift : clx m = S3Core.clock k c0.p c0.i + 1 := by
    rw [← hcm, ← hp, ← hi]; exact ColumnWalkCore.clock_lift c0
  have p1 := Leaf_jointsmaller.clock_pos c0
  have b := Leaf_jointthreeshifts.bit_clock_le c0
  have g := Leaf_smalledge.core_grid c0
  refine ⟨by omega, ?_, ?_⟩
  · rw [lift, Nat.add_sub_cancel]; exact b
  · rw [← hem, ← hcore, lift,
      show S3Core.clock k c0.p c0.i + 1 - 2 = S3Core.clock k c0.p c0.i - 1 by omega]
    exact g

/-- The first witness of a walk state is at most P (as `Leaf_jointthreeshifts.N_le`). -/
theorem mid_N_le {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {x y : ℚ} {gx gy c : ℕ} {R : ℚ} (m : Mid P v x y gx gy c R) :
    m.cA.core + 1 ≤ P ∧ m.N ≤ P := by
  have pr := m.proj
  have aP : m.cA.core + 1 ≤ P := by
    have := Leaf_jointthreeshifts.core_le_stage m.cA; have := m.cA.stage_le
    have := data.cut; linarith
  refine ⟨aP, ?_⟩
  have e := pr.2.2.2.2.1
  have d : ((baseOf m.cB).val + 1 - T^[m.s] m.cA.core) / 2 ^ m.s ≤
      (baseOf m.cB).val + 1 - T^[m.s] m.cA.core :=
    div_le_self (by linarith [pr.1.1]) (one_le_pow₀ (by norm_num))
  have bx := pr.2.2.2.1
  linarith

/-- The base of a projection is at most its larger core (`Lag` at 0, or `b ≤ x` at lag 0). -/
theorem base_le {b : OmegaBase} {a N : ℚ} {s : ℕ} (pr : Projection b a s N) : b.val ≤ a := by
  rcases Nat.eq_zero_or_pos s with h | h
  · have := pr.2.2.2.1
    rw [h, Function.iterate_zero, id_eq] at this
    exact this
  · have := pr.1.2 0 h
    rw [Function.iterate_zero, id_eq] at this
    linarith

/-! ## The order is kept, and a smaller reset raises the lag -/

/-- **The order is kept in a reset.** If arm x was larger and the new frame names
it smaller, then the old stages are within `b_{m_A} ≤ 1/2` and each stage is within 1/4 of its
core, so both threshold lags are zero: the fixed-lag case, excluded by the reset setting. If arm
x was smaller, its lowered stage stays below arm y's, so it cannot become larger. -/
theorem flip_kept {P v x y : ℚ} {k gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) (low : XLowered m m1) (j0 : m.jx = 0)
    (b2 : bit (clx m - 1) ≤ 1/2)
    (hf : ¬ (m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0))) : m1.flip = m.flip := by
  obtain ⟨jy, ey⟩ := CWDouble.y_stable m m1
  have st := arm_stages m
  have st1 := arm_stages m1
  have sx : Splits.sj m.ex m.jx = m.ex := by rw [j0]; simp [Splits.sj]
  have nx := low.2.1
  have bp := bit_pos (clx m - 1)
  have o := m.order
  have o1 := m1.order
  cases hm : m.flip <;> cases hm1 : m1.flip
  · rfl
  · exfalso
    obtain ⟨sA, sB⟩ := st.1 hm
    obtain ⟨sB1, sA1⟩ := st1.2 hm1
    obtain ⟨-, -, -, -, ea, eb⟩ := Mid.arms_false m hm
    obtain ⟨-, -, -, -, ea1, eb1⟩ := Mid.arms_true m1 hm1
    rw [jy, ey] at sA1
    -- α = m.ex = m.cA.core = m.cA.stage; β = m.cB.stage; new x stage α − b ≤ β ≤ α
    have q1 := stage_quarter m.cB
    have q2 := stage_quarter m1.cB
    have c1 := Leaf_jointthreeshifts.core_le_stage m.cB
    have lt0 : m.cA.core < (baseOf m.cB).val + 1 := by
      show m.cA.core < m.cB.core + 1
      rw [← ea]; linarith
    have lt1 : m1.cA.core < (baseOf m1.cB).val + 1 := by
      show m1.cA.core < m1.cB.core + 1
      rw [← eb1, ← ea1, ey, eb]; linarith
    have s0 : m.s = 0 := S3Project.Lag.unique m.proj.1
      ⟨by simpa using lt0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have s1 : m1.s = 0 := S3Project.Lag.unique m1.proj.1
      ⟨by simpa using lt1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    exact hf ⟨by rw [s0, s1], Or.inr s0⟩
  · exfalso
    obtain ⟨sB, sA⟩ := st.2 hm
    obtain ⟨sA1, sB1⟩ := st1.1 hm1
    rw [jy, ey] at sB1
    linarith
  · rfl

/-- **A smaller reset raises the lag ("with s' > s").** With x the smaller side before and
after, the new base `b'` is below the old `b = α` (its stage is `α − b_{m_A}`), so `T^i a < b'+1`
forces `T^i a < b+1`: the threshold lag cannot drop, and in the reset setting it changes. -/
theorem smaller_lag {P v x y : ℚ} {k gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) (low : XLowered m m1)
    (hm : m.flip = true) (hm1 : m1.flip = true)
    (hf : ¬ (m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0))) :
    m.s < m1.s ∧ m1.cA.core = m.cA.core := by
  obtain ⟨-, ey⟩ := CWDouble.y_stable m m1
  obtain ⟨-, -, -, -, ea, eb⟩ := Mid.arms_true m hm
  obtain ⟨-, -, -, -, ea1, eb1⟩ := Mid.arms_true m1 hm1
  have sB1 := ((arm_stages m1).2 hm1).1
  have cl := Leaf_jointthreeshifts.core_le_stage m1.cB
  have nx := low.2.1
  have bp := bit_pos (clx m - 1)
  have lt : m1.cB.core < m.cB.core := by rw [← ea]; linarith
  have ac : m1.cA.core = m.cA.core := by rw [← eb1, ← eb, ey]
  refine ⟨?_, ac⟩
  have le : m.s ≤ m1.s := by
    by_contra h
    push Not at h
    have a1 := m.proj.1.2 m1.s h
    have a2 := m1.proj.1.1
    rw [ac] at a2
    change m.cB.core + 1 ≤ _ at a1
    change _ < m1.cB.core + 1 at a2
    linarith
  have ne : m1.s ≠ m.s := fun e => hf ⟨e, Or.inl (by rw [hm, hm1])⟩
  omega

/-! ## The larger reset without `s ≤ K` -/

/-- **Larger reset as `Gain`, for every lag.** `LeafResetSplit`'s `ofLarger` without
`s ≤ K`: amplification to the old core a at `K₁ ≥ 2K − s + 2`, then transport from a on grid
`m' ≤ K` with `L' = K₁ − m' ≥ ν + 1`. This covers the exceptional larger reset at `s = K + 1`. -/
theorem ofLargerGen {a Y Y' : ℚ} {s n m' s' ν d₁ m₁ : ℕ}
    (amp : CellTrace (a + 1) (cellR Y n) d₁ (cellR a m₁))
    (gain : 2*(hmax Y + 1 + n) + 2 ≤ hmax a + 1 + m₁ + s)
    (tr : Transport a Y' m' s' ν) (below : Y' ≤ a) (mK : m' ≤ hmax Y + 1 + n)
    (guard : ν + 1 + m' + s ≤ 2*(hmax Y + 1 + n) + 2) (Y1 : 1 ≤ Y') :
    ∃ d kk', CellTrace 2 (cellR Y n) d (cellR Y' kk') ∧
      Gain false false (hmax Y + 1 + n) s (hmax Y' + 1 + kk') s' 0 := by
  obtain ⟨d, m, tr', prec, mono⟩ := tr.reach m₁ (hmax a + 1 + m₁ - m') (by omega) (by omega)
  exact ⟨d₁ + d, m, ((amp.lower (by linarith)).append tr').lower (by linarith),
    Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩⟩

/-! ## The named inputs: the larger reset -/

/-- **Named input: the witness facts of the larger reset.** In the
reset setting with x the larger side before and after (so the lag changed): the new run is empty
(`I = 0`, "a nonempty run would end at a and contain no infinite witness"), the new first witness
is at most the old core α ("a changed witness, `N(b,a') ≤ a`": without a changed witness
the lag stays fixed), and α has stage at least b ("round the new witness up to a"). -/
def LargerWitness : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    m.flip = false → m1.flip = false → m1.s ≠ m.s →
    m1.jx = 0 ∧ m1.N ≤ m.cA.core ∧ OrderedOmegaDerivative (baseOf m1.cB) m.cA.core

/-- **Named input: the band facts of the amplification at α.** In the same setting:
`x = T^s α ≥ 15/8`, and the base b is 1 or at least 5/4 (the inputs of
`Translate.amplify_priced` that the state does not supply; `b = 1 → x < 2` is proved). -/
def AmpBand : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    m.flip = false → m1.flip = false → m1.s ≠ m.s →
    15/8 ≤ T^[m.s] m.cA.core ∧ ((baseOf m.cB).val = 1 ∨ 5/4 ≤ (baseOf m.cB).val)

/-! ## Main theorem -/

/-- **`Leaf_resetsplit.ResetGain`, PROVED UNDER `LargerWitness` and `AmpBand`**.
The order is kept (`flip_kept`). With x smaller, the lag rises
(`smaller_lag`) and `LeafSmallEdge`'s edge, depth and gap lemmas give `reset_smaller_gap`'s inputs.
With x larger, transport from α on grid `clx − 1` (`BottomTransport.transport`) after the
amplification to α (`Translate.amplify_priced`) gives `ofLargerGen`'s inputs. -/
theorem resetGain (wit : LargerWitness) (band : AmpBand) : ResetGain := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hf
  obtain ⟨c2, b2, gα⟩ := old_clock data hk kl arms m
  have fk := flip_kept m m1 low j0 b2 hf
  obtain ⟨mx1, my2⟩ := Leaf_resetsplit.cond_low j0 cond
  have ex := mx_eq m
  have ih := data.ih
  have fa : IsFusible m.cA.core := m.cA.limit.1
  obtain ⟨aP, NP⟩ := mid_N_le data m
  have hYa := m.proj.2.2.2.2.2.2.1
  have hK' : m.K = hmax ((m.cA.core + m.N) / 2) + 1 + kk := by rw [hY]; exact hK
  cases hm : m.flip
  · -- the larger reset
    have hm1 : m1.flip = false := by rw [fk, hm]
    have sne : m1.s ≠ m.s := fun e => hf ⟨e, Or.inl (by rw [hm, hm1])⟩
    obtain ⟨I0, Nα, wα⟩ := wit data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hm hm1 sne
    obtain ⟨lo, core⟩ := band data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hm hm1 sne
    have ey := my_eq m
    rw [hm] at ex ey
    simp only [cond_false] at ex ey
    obtain ⟨-, -, -, -, ea, -⟩ := Mid.arms_false m hm
    obtain ⟨-, -, -, -, ea1, -⟩ := Mid.arms_false m1 hm1
    have nx := low.2.1
    -- the new core a' = α − b_{m_A}, on grid m_A = clx m − 1 with α
    have a' : m1.cA.core = m.cA.core - bit (clx m - 1) := by
      rw [← ea1, ← ea, ← nx, I0]; simp [Splits.sj]
    have gα' : EnxLimit.Grid m.cA.core (clx m - 1) := by rw [← ea]; exact gUp gα (by omega)
    have ga' : EnxLimit.Grid m1.cA.core (clx m - 1) := by
      rw [a']; exact gSub gα' (ColumnWalkCore.gbit le_rfl)
    -- the base b on grid m_B − 1
    have hcy := Leaf_limitcell2.y_clock m m1
    have cB1 : S3Core.clock (k+1) m1.cB.p m1.cB.i = clx m.swap := by
      rw [← hcy]; unfold clx
      show _ = (bif (!m1.flip) then S3Core.clock (k+1) m1.cB.p m1.cB.i
        else S3Core.clock (k+1) m1.cA.p m1.cA.i)
      rw [hm1]; rfl
    have gb : EnxLimit.Grid (baseOf m1.cB).val (clx m.swap - 1) := by
      rw [← cB1]; exact Leaf_smalledge.core_grid m1.cB
    have cy1 : 1 ≤ clx m.swap := by rw [← cB1]; exact Leaf_jointsmaller.clock_pos m1.cB
    have tr := BottomTransport.transport ih (baseOf m1.cB) m1.cA.limit.1 fa
      (base_le m1.proj) (by linarith) wα m1.proj Nα ga' gα' gb
    -- the amplification to α at K₁ ≥ 2K − s + 2
    have unit : (baseOf m.cB).val = 1 → T^[m.s] m.cA.core < 2 := fun h => by
      have := m.proj.1.1; rw [h] at this; linarith
    have grid : EnxLimit.Grid (S^[0] m.cA.core) (hmax ((m.cA.core + m.N) / 2) + kk) := by
      have gα2 : EnxLimit.Grid m.cA.core (clx m - 2) := by rw [← ea]; exact gα
      simp only [Function.iterate_zero, id_eq]; exact gUp gα2 (by omega)
    obtain ⟨d₁, m₁, amp, gain⟩ :=
      Translate.amplify_priced ih fa m.proj NP m.cA.limit lo core unit 0 grid
    simp only [Function.iterate_zero, id_eq] at amp gain
    -- below α and above 1
    have bp := bit_pos (clx m - 1)
    have below : (m1.cA.core + m1.N) / 2 ≤ m.cA.core := by linarith
    have Y1 : 1 ≤ (m1.cA.core + m1.N) / 2 := by
      have := base_le m1.proj
      have := (baseOf m1.cB).2.2
      have := m1.proj.2.1.1
      linarith
    obtain ⟨d, kk', t, g⟩ := ofLargerGen amp gain tr below (by omega) (by omega) Y1
    refine ⟨d, kk', ?_, ?_⟩
    · rw [hR, ← hY]; exact t
    · rw [hm1, I0, hK']; exact g
  · -- the smaller reset
    have hm1 : m1.flip = true := by rw [fk, hm]
    obtain ⟨lt, ac⟩ := smaller_lag m m1 low hm hm1 hf
    rw [hm] at ex
    simp only [cond_true] at ex
    have pr₁ : Projection (baseOf m1.cB) m.cA.core m1.s m1.N := by rw [← ac]; exact m1.proj
    obtain ⟨E, bp, xE, EY, gE, gap⟩ :=
      Leaf_smalledge.next_edge_gap ih fa m.proj NP aP pr₁ lt kk
    have cx : S3Core.clock (k+1) m1.cB.p m1.cB.i = clx m := by
      rw [← low.2.2]; unfold clx; rw [hm1]; rfl
    have gb : EnxLimit.Grid (baseOf m1.cB).val (clx m - 1) := by
      rw [← cx]; exact Leaf_smalledge.core_grid m1.cB
    have gm := Leaf_smalledge.new_mid_grid ih fa (by linarith) pr₁ gb
    have sa := Leaf_smalledge.lag_le_height ih fa (by linarith) pr₁.1
    have L := S3Link.markLift ih fa m.proj NP
    have fnew : IsFusible ((m.cA.core + m1.N) / 2) := by rw [← ac]; exact m1.proj.2.2.2.2.2.1
    have sK : m.s ≤ hmax ((m.cA.core + m.N) / 2) + 1 + kk := by omega
    have lagK : m1.s + 2 ≤ hmax ((m.cA.core + m.N) / 2) + 1 + kk := by omega
    have fit : max (hmax m.cA.core + 1) (m1.s + 1 + (clx m - 1)) + m.s ≤
        2 * (hmax ((m.cA.core + m.N) / 2) + 1 + kk) + 2 := by
      rcases le_total (hmax m.cA.core + 1) (m1.s + 1 + (clx m - 1)) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    obtain ⟨d, m', t, h1, h2⟩ :=
      Leaf_smalledge.reset_smaller_gap (s' := m1.s) L bp xE EY gE fnew gm fit gap sK lagK
    have Y1 : 1 ≤ (m.cA.core + m1.N) / 2 := by
      have := base_le pr₁
      have := (baseOf m1.cB).2.2
      have := pr₁.2.1.1
      linarith
    refine ⟨d, m', ?_, ?_⟩
    · rw [hR, ← hY, ac]; exact t.lower (by linarith)
    · rw [hm1, hK', ac]
      exact Leaf_resetsplit.gain_smaller sK (by omega) h2

/-! ## Built into the consumers -/

/-- `LeafResetSplit`'s `ResetTraceSplit`. -/
theorem resetSplit (wit : LargerWitness) (band : AmpBand) : Leaf_resetsplit.ResetTraceSplit :=
  Leaf_resetsplit.resetSplit (resetGain wit band)

/-- `Leaf_limitsplit.LimitCellSplit` from `LeafLimitCell2`'s `FixedTrace`. -/
theorem limitCellSplit (fixed : Leaf_limitcell2.FixedTrace) (wit : LargerWitness)
    (band : AmpBand) : Leaf_limitsplit.LimitCellSplit :=
  Leaf_resetsplit.limitCellSplit_gain fixed (resetGain wit band)

/-- **Walk** with the limit side from `FixedTrace`, `LargerWitness` and `AmpBand`. -/
theorem walk_leaves (iw : CWStart.InitialWalk) (fixed : Leaf_limitcell2.FixedTrace)
    (wit : LargerWitness) (band : AmpBand) (joint : CWDouble.JointMove)
    (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  Leaf_resetsplit.walk_leaves iw fixed (resetGain wit band) joint hd atL

#print axioms arm_stages
#print axioms stage_quarter
#print axioms old_clock
#print axioms mid_N_le
#print axioms base_le
#print axioms flip_kept
#print axioms smaller_lag
#print axioms ofLargerGen
#print axioms resetGain
#print axioms resetSplit
#print axioms limitCellSplit
#print axioms walk_leaves

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_resetgain

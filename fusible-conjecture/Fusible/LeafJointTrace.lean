-- `LeafJointTrace`: the joint trace `Leaf_jointlanding.JointTrace`.
module

public import Fusible.LeafJointLanding

@[expose] public section

/-! **The joint trace, by the three cases.** `JointTrace` (`LeafJointLanding`)
asks, in the joint case (both roofs drop a tick, both stages limits, margins (0,0) or (−1,0)),
for a trace from the visited cell to the new projection with its precision and step count. There are three cases.

1. if `s(b',a) > s`, the smaller reset first;
2. otherwise, if `a' ≥ b'` and `N(b',a') ≤ a`, the larger reset to the pair: amplify to a and
   transport on grid `m_A = K`;
3. otherwise the three shifts with the rank-two landing.

This module proves:
* the dispatch (`jointTrace`): the three cases cover `JointTrace`;
* case 2 from the amplification (`PairAmp`), the witness (`Witness`), `I = 0` (`NoRun`) and the
  short-side run (`ShortRun`): the transport is the proved `BottomTransport.transport`, and its
  guard `ν(b') + s ≤ K + 1`, `J ≤ m_B`, `m_A = K` and all three margins are proved here;
* case 3's arithmetic for both readings of the new frame: the counts (double equality and
  the short case) pay both margins and τ + 1 (`count3`). Across a crossing the old lag is zero
  (`crossed_lag`), so the counts work in either order of the new frame.

What stays named: case 1 whole (`SmallerFirst`), case 3's trace with its count (`ThreeShifts`), and
the four inputs of case 2. Nothing is restated: `State`, `Frame`, `CeilingCore`, `Lowered`,
`JointTrace`, `Transport` and `Projection` are imported. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointtrace
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open Leaf_jointlanding (Lowered JointTrace)
noncomputable section

/-! ## The joint situation and the goal -/

/-- The new frame keeps the order: its larger core is arm A's (the old larger core a) lowered. -/
def Kept {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (fr : CWStart.Frame P v X V H (k+1)) : Prop :=
  Lowered st.cA fr.cA ∧ Lowered st.cB fr.cB

/-- The new frame reverses the order (a crossing, "Order anew after changes"). -/
def Crossed {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (fr : CWStart.Frame P v X V H (k+1)) : Prop :=
  Lowered st.cA fr.cB ∧ Lowered st.cB fr.cA

/-- The new run lengths read by arm: `I` on arm A (old core a), `J` on arm B (old core b)
("new run lengths I,J"). -/
def Runs {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (fr : CWStart.Frame P v X V H (k+1)) (I J : ℕ) : Prop :=
  (Kept st fr ∧ I = fr.cA.j ∧ J = fr.cB.j) ∨ (Crossed st fr ∧ I = fr.cB.j ∧ J = fr.cA.j)

/-- The premises of `JointTrace`, bundled. -/
structure Setup {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk))
    (fr : CWStart.Frame P v X V H (k+1)) : Prop where
  k0k : k0 v n D ≤ k
  kD : k < D
  dV : roof (V - bit H) (k+1) + bit (k+1) = roof (V - bit H) k
  dX : roof (X + bit H) (k+1) + bit (k+1) = roof (X + bit H) k
  hY : st.Y = Y
  hK : st.K = hmax Y + 1 + kk
  d0 : st.d0 = 0
  lv : st.Level 0
  ja : st.cA.j = 0
  jb : st.cB.j = 0
  a0 : st.A0 ≤ 0
  b0 : st.B0 ≤ 0
  low : Kept st fr ∨ Crossed st fr

/-- The conclusion of `JointTrace` for `st` and `fr`: a trace from the visited cell to the cell
over the new projection whose precision K' and steps d give both margins (11) ≥ 0 and τ + 1 on
grid k+1 (by `Lowered`: both margins ≥ 1 and τ + 2 before the increment). -/
def Goal {P v X V : ℚ} {H k : ℕ} {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk))
    (fr : CWStart.Frame P v X V H (k+1)) : Prop :=
  ∃ (d kk' : ℕ), CellTrace 2 (cellR Y kk) d (cellR fr.Y kk') ∧
    (S3Core.clock (k+1) fr.cA.p fr.cA.i : ℤ) + fr.cB.j ≤ (hmax fr.Y + 1 + kk' : ℕ) ∧
    (fr.s : ℤ) + S3Core.clock (k+1) fr.cB.p fr.cB.i + fr.cA.j ≤ (hmax fr.Y + 1 + kk' : ℕ) ∧
    st.τ + 1 ≤ (d : ℤ) + (hmax fr.Y + 1 + kk' : ℕ) - (k+1 : ℕ) - fr.cA.j - fr.cB.j

/-- **Case 1 condition:** `s(b',a) > s`, the lag of the new smaller-side core b'
(arm B's new core) against the old larger core a exceeds the old lag. -/
def Smaller {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (fr : CWStart.Frame P v X V H (k+1)) : Prop :=
  (Kept st fr ∧ ∃ s₁ N₁, S3Project.Projection (baseOf fr.cB) st.cA.core s₁ N₁ ∧ st.s < s₁) ∨
  (Crossed st fr ∧ ∃ s₁ N₁, S3Project.Projection (baseOf fr.cA) st.cA.core s₁ N₁ ∧ st.s < s₁)

/-- **Case 2 condition:** `a' ≥ b'` (the new frame keeps arm A on top) and
`N(b',a') ≤ a` (the first witness of the new pair is at most the old core a). -/
def Larger {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (fr : CWStart.Frame P v X V H (k+1)) : Prop :=
  Kept st fr ∧ fr.N ≤ st.cA.core

/-! ## Named inputs -/

/-- **Case 1, the smaller reset first.** Under `s(b',a) > s`: the
smaller reset at old a (`S3Amplify.reset_smaller`, gain ≥ K−s+2 ≥ J+1, ≥ J+2 if A was short,
and ≥ 4 on the lag margin) leaves the larger move funded, and rule 1 (the one limit change)
 finishes. The composite is asked in `JointTrace`'s form. -/
def SmallerFirst : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → Smaller st fr → Goal st fr

/-- **Case 2 input: the amplification to a ("Amplification gains K−s+2"; "Amplify
to a"; "At least one step elapses").** A trace from the visited cell to the cell over the
old larger core a, with at least one step and precision ≥ 2K − s + 2 (gain K − s + 2). This is
`S3Amplify.amplify` at `j = 0` (proved there under `MarkLift` and the edge `BottomPrice`), with
the step count kept. -/
def PairAmp : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → Larger st fr →
    ∃ d₁ m₁ : ℕ, 1 ≤ d₁ ∧ CellTrace (st.cA.core + 1) (cellR Y kk) d₁ (cellR st.cA.core m₁) ∧
      2 * (hmax Y + 1 + kk) + 2 ≤ hmax st.cA.core + 1 + m₁ + st.s

/-- Case 2 requires the old larger core a to have stage at least b'. -/
def Witness : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → Larger st fr →
    OrderedOmegaDerivative (baseOf fr.cB) st.cA.core

/-- **Case 2 input: `I = 0` ("Here I = 0").** In case 2 arm A's new stage is a
limit. -/
def NoRun : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → Larger st fr → fr.cA.j = 0

/-- **The short side has a new run ("it must be a run end, with positive new run
length"; "Its first lowered stage is a successor").** An eligible limit core whose
roof drops a tick gets a positive run length. (Eligible = 1 or a run end y + 2g(y); `Lowered`
already excludes 1.) Used in case 2 for "any short side must be B". -/
def ShortRun : Prop :=
  ∀ {P v A A' : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k)
    (c' : S3Core.CeilingCore P v A' (k+1)),
    c.j = 0 → S3Core.Eligible c.core → Lowered c c' → 0 < c'.j

/-- **Case 3, the three shifts.** Neither reset applies. The two
displacement formulas hold on the rectangle, the lag is kept (across a crossing both
lags are zero), the initial half ticks (in the short case the
predecessor's missing `b_{K+2}`) give the actual next base, which lands at precision ≥ K+2 since
Y has rank at least two (from the rank-two-on-descent clause), and removing
both runs in both orders gives the counts: in double equality
`K' ≥ K+2+max(I,J)` with `1+I+J` steps; with a short side of run `u₁` and the other `u₂`,
`K' ≥ K+2+max(u₁−1,u₂)` with `u₁+u₂` steps. -/
def ThreeShifts : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1)),
    Setup data st fr → ¬ Smaller st fr → ¬ Larger st fr →
    ∃ (I J d kk' : ℕ), Runs st fr I J ∧ fr.s = st.s ∧
      CellTrace 2 (cellR Y kk) d (cellR fr.Y kk') ∧
      (st.mA = st.K → st.s + st.mB = st.K →
        st.K + 2 + max I J ≤ hmax fr.Y + 1 + kk' ∧ 1 + I + J ≤ d) ∧
      (st.mA = st.K + 1 →
        st.K + 2 + max (I - 1) J ≤ hmax fr.Y + 1 + kk' ∧ I + J ≤ d) ∧
      (st.s + st.mB = st.K + 1 →
        st.K + 2 + max (J - 1) I ≤ hmax fr.Y + 1 + kk' ∧ I + J ≤ d)

/-! ## Facts about ceiling cores -/

/-- A limit stage is its own core. -/
theorem stage_core {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) (hj : c.j = 0) :
    c.stage = c.core := by
  rw [← c.run, hj]; simp [Splits.sj]

/-- The stage lies on the grid of its clock (`depth`). -/
theorem stage_grid {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    EnxLimit.Grid c.stage (S3Core.clock k c.p c.i) := by
  obtain ⟨e, le⟩ := StrictCharts.least_exists c.lag.1
  exact gUp le.1 (c.depth e le).le

/-- **The core lies on a grid below its clock ("ν(b') ≤ m_B").** At `j = 0` the core is the
stage (`depth`); at `j > 0` the core lies on grid `h(core)` and `h(core) + j + 1 ≤ m`
(`run_clock`). -/
theorem core_grid {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    ∃ ν, EnxLimit.Grid c.core ν ∧ ν + 1 ≤ S3Core.clock k c.p c.i := by
  rcases Nat.eq_zero_or_pos c.j with h | h
  · obtain ⟨e, le⟩ := StrictCharts.least_exists c.lag.1
    refine ⟨e, ?_, c.depth e le⟩
    rw [← stage_core c h]; exact le.1
  · obtain ⟨p, hp⟩ := FusH.dyadic_self (fusH_hmax c.limit.1)
    refine ⟨hmax c.core, ⟨p, hp⟩, ?_⟩
    have := c.run_clock h; omega

/-- **The run is below the clock ("I ≤ m_A").** -/
theorem run_le {P v A : ℚ} {k : ℕ} (c : S3Core.CeilingCore P v A k) :
    c.j + 1 ≤ S3Core.clock k c.p c.i ∨ c.j = 0 := by
  rcases Nat.eq_zero_or_pos c.j with h | h
  · exact Or.inr h
  · exact Or.inl (by have := c.run_clock h; omega)

/-- **Across a crossing the old lag is zero.** If the lowered smaller-side
stage overtakes the lowered larger one, the old stages are within one, so `s = 0`. -/
theorem crossed_lag {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (fr : CWStart.Frame P v X V H (k+1)) (ja : st.cA.j = 0) (jb : st.cB.j = 0)
    (cr : Crossed st fr) : st.s = 0 := by
  obtain ⟨⟨-, sA, -, -⟩, ⟨-, sB, -, -⟩⟩ := cr
  have o := fr.order
  rw [sA, sB] at o
  have b1 : bit (S3Core.clock k st.cA.p st.cA.i) ≤ 1 := by
    have := Theorem6.bit_le (Nat.zero_le (S3Core.clock k st.cA.p st.cA.i))
    rwa [ColumnWalkCore.bit_eq 0, pow_zero, div_one] at this
  have b2 := bit_pos (S3Core.clock k st.cB.p st.cB.i)
  have lt : st.cA.core < (baseOf st.cB).val + 1 := by
    show st.cA.core < st.cB.core + 1
    rw [← stage_core st.cA ja, ← stage_core st.cB jb]; linarith
  have lag0 : S3Project.Lag (baseOf st.cB) st.cA.core 0 :=
    ⟨by simpa using lt, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  exact S3Project.Lag.unique st.proj.1 lag0

/-! ## The counts pay -/

/-- **Case 3's counts pay both margins and τ.** With the joint clocks and the
argument's counts (double equality: `K+2+max(I,J)`, `1+I+J` steps; short A: `K+2+max(I−1,J)`,
`I+J` steps; short B: `K+2+max(J−1,I)`, `I+J` steps), the new clocks `m+1` pay
`m_A+1+J`, `s+m_B+1+I` and `K+2+I+J` against `K'` and `d + K'`. -/
theorem count3 {K mA mB s I J K' d : ℕ}
    (cl : (mA = K ∧ s + mB = K) ∨ (mA = K + 1 ∧ s + mB = K) ∨ (mA = K ∧ s + mB = K + 1))
    (c1 : mA = K → s + mB = K → K + 2 + max I J ≤ K' ∧ 1 + I + J ≤ d)
    (c2 : mA = K + 1 → K + 2 + max (I - 1) J ≤ K' ∧ I + J ≤ d)
    (c3 : s + mB = K + 1 → K + 2 + max (J - 1) I ≤ K' ∧ I + J ≤ d) :
    mA + 1 + J ≤ K' ∧ s + mB + 1 + I ≤ K' ∧ K + 2 + I + J ≤ d + K' := by
  have := le_max_left I J; have := le_max_right I J
  have := le_max_left (I - 1) J; have := le_max_right (I - 1) J
  have := le_max_left (J - 1) I; have := le_max_right (J - 1) I
  rcases cl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨e1, e2⟩ := c1 h1 h2; omega
  · obtain ⟨e1, e2⟩ := c2 h1; omega
  · obtain ⟨e1, e2⟩ := c3 h2; omega

/-- The clock relation of the joint case in plain numbers (`Leaf_jointmove.joint_clocks`). -/
theorem clocks {P v X V r : ℚ} {n D l H k : ℕ} {data : Integration.Local P v X V r n D l H}
    {Y : ℚ} {kk : ℕ} {st : State P v X V H k (cellR Y kk)} {fr : CWStart.Frame P v X V H (k+1)}
    (S : Setup data st fr) :
    (st.mA = st.K ∧ st.s + st.mB = st.K) ∨ (st.mA = st.K + 1 ∧ st.s + st.mB = st.K) ∨
      (st.mA = st.K ∧ st.s + st.mB = st.K + 1) := by
  rcases Leaf_jointmove.joint_clocks st S.lv S.ja S.jb S.a0 S.b0 with h | ⟨a, b, -⟩ | ⟨a, b, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, b⟩)
  · exact Or.inr (Or.inr ⟨a, b⟩)

/-- τ in the joint case: `τ = K − k` (`d₀ = 0`, `j_A = j_B = 0`). -/
theorem tau_eq {P v X V r : ℚ} {n D l H k : ℕ} {data : Integration.Local P v X V r n D l H}
    {Y : ℚ} {kk : ℕ} {st : State P v X V H k (cellR Y kk)} {fr : CWStart.Frame P v X V H (k+1)}
    (S : Setup data st fr) : st.τ = (st.K : ℤ) - k := by
  show st.d0 + st.K - k - st.cA.j - st.cB.j = _
  rw [S.d0, S.ja, S.jb]; push_cast; ring

/-- **Case 3 from `ThreeShifts`.** The counts are turned into the goal
for either reading of the new frame; across a crossing both lags are zero (`crossed_lag`). -/
theorem threeShifts_goal (h3 : ThreeShifts) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) {Y : ℚ} {kk : ℕ}
    (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1))
    (S : Setup data st fr) (n1 : ¬ Smaller st fr) (n2 : ¬ Larger st fr) : Goal st fr := by
  obtain ⟨I, J, d, kk', runs, hs, t, c1, c2, c3⟩ := h3 data st fr S n1 n2
  obtain ⟨g1, g2, g3⟩ := count3 (clocks S) c1 c2 c3
  have ht := tau_eq S
  have mA : st.mA = S3Core.clock k st.cA.p st.cA.i := rfl
  have mB : st.mB = S3Core.clock k st.cB.p st.cB.i := rfl
  refine ⟨d, kk', t, ?_⟩
  rcases runs with ⟨⟨LA, LB⟩, hI, hJ⟩ | ⟨cr, hI, hJ⟩
  · obtain ⟨-, -, -, eA⟩ := LA
    obtain ⟨-, -, -, eB⟩ := LB
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega
  · have s0 := crossed_lag st fr S.ja S.jb cr
    obtain ⟨⟨-, -, -, eA⟩, ⟨-, -, -, eB⟩⟩ := cr
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

/-! ## Case 2: the larger reset to the pair -/

/-- **Case 2 from its inputs.** Amplify to a (`PairAmp`), then transport on grid `m_A = K` with
the new smaller core b' (`BottomTransport.transport`, proved, with `a` a witness for b'). The
guard `ν(b') + 1 + K + s ≤ 2K + 2` holds since `ν(b') ≤ m_B` (`core_grid`) and `s + m_B ≤ K + 1`.
`I = 0` (`NoRun`) and `ShortRun` give `m_A = K` ("any short side must be B"). Then precision
≥ 2K − s + 2 covers `J + 1` (`J ≤ m_B`, `run_le`), the transport leaves `K − s + 2` net of the
new lag, and at least one step elapses. The composition is
`S3Amplify.reset_larger`'s, with the step count kept. -/
theorem larger_goal (amp : PairAmp) (wit : Witness) (nr : NoRun) (sr : ShortRun)
    {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) {Y : ℚ} {kk : ℕ}
    (st : State P v X V H k (cellR Y kk)) (fr : CWStart.Frame P v X V H (k+1))
    (S : Setup data st fr) (n1 : ¬ Smaller st fr) (lg : Larger st fr) : Goal st fr := by
  have i0 : fr.cA.j = 0 := nr data st fr S n1 lg
  have wB := wit data st fr S n1 lg
  obtain ⟨d₁, m₁, d1, amp1, gain⟩ := amp data st fr S n1 lg
  obtain ⟨⟨LA, LB⟩, NB⟩ := lg
  have LA' := LA
  obtain ⟨-, sA, -, cA⟩ := LA
  obtain ⟨-, -, -, cB⟩ := LB
  have mA : st.mA = S3Core.clock k st.cA.p st.cA.i := rfl
  have mB : st.mB = S3Core.clock k st.cB.p st.cB.i := rfl
  have cl := clocks S
  have ht := tau_eq S
  have hK := S.hK
  -- m_A = K: a short A would have a new run (`ShortRun`), but I = 0
  have mAK : st.mA = st.K := by
    rcases Leaf_jointmove.joint_clocks st S.lv S.ja S.jb S.a0 S.b0 with h | ⟨-, -, el⟩ | h
    · exact h.1
    · have := sr st.cA fr.cA S.ja el LA'; omega
    · exact h.1
  -- the old core a and the new core a' on grid m_A = K
  have hα : st.cA.stage = st.cA.core := stage_core st.cA S.ja
  have hα' : fr.cA.stage = fr.cA.core := stage_core fr.cA i0
  have gα : EnxLimit.Grid st.cA.core st.mA := by rw [← hα]; exact stage_grid st.cA
  have ga' : EnxLimit.Grid fr.cA.core st.mA := by
    rw [← hα', sA, hα]; exact Joint.grid_sub gα (Joint.grid_bit _)
  -- the new smaller core on a grid ν ≤ m_B, and its run J ≤ m_B
  obtain ⟨ν, gν, hν⟩ := core_grid fr.cB
  have rJ := run_le fr.cB
  -- transport (proved) from a to the new projection
  have ba : (baseOf fr.cB).val ≤ fr.cA.core := by
    show fr.cB.core ≤ fr.cA.core
    have := S3Core.sj_ge fr.cB.core fr.cB.j
    rw [fr.cB.run] at this
    rw [← hα']; exact this.trans fr.order
  have BP : st.cA.core ≤ P := by
    have := st.cA.stage_le; have := data.cut; rw [← hα]; linarith
  have tr : S3Amplify.Transport st.cA.core fr.Y st.mA fr.s ν :=
    BottomTransport.transport data.ih (baseOf fr.cB) fr.cA.limit.1 st.cA.limit.1 ba BP wB
      fr.proj NB ga' gα gν
  rw [← hK] at gain
  obtain ⟨d₂, m, t₂, hs, hm⟩ := tr.reach m₁ (hmax st.cA.core + 1 + m₁ - st.mA)
    (by omega) (by omega)
  -- the trace: the amplification, then the transport, above 2
  have Ya : fr.Y ≤ st.cA.core := by
    show (fr.cA.core + fr.N) / 2 ≤ st.cA.core
    have := bit_pos (S3Core.clock k st.cA.p st.cA.i)
    have e : fr.cA.core = st.cA.core - bit (S3Core.clock k st.cA.p st.cA.i) := by
      rw [← hα', sA, hα]
    linarith
  have Y1 : 1 ≤ fr.Y := by
    show 1 ≤ (fr.cA.core + fr.N) / 2
    have := WalkAdapter.core_one fr.cA
    have := fr.proj.2.1.1
    linarith
  have t : CellTrace 2 (cellR Y kk) (d₁ + d₂) (cellR fr.Y m) :=
    ((amp1.lower (by linarith)).append t₂).lower (by linarith)
  refine ⟨d₁ + d₂, m, t, ?_, ?_, ?_⟩ <;> push_cast <;> omega

/-! ## The joint trace -/

/-- **`Leaf_jointlanding.JointTrace`, PROVED UNDER the case inputs.**
Case 1 (`SmallerFirst`) when `s(b',a) > s`; otherwise case 2 (`larger_goal`) when `a' ≥ b'` and
`N(b',a') ≤ a`; otherwise case 3 (`threeShifts_goal`). -/
theorem jointTrace (h1 : SmallerFirst) (amp : PairAmp) (wit : Witness) (nr : NoRun)
    (sr : ShortRun) (h3 : ThreeShifts) : JointTrace := by
  intro P v X V r n D l H k data k0k kD dV dX Y kk st hY hK d0 lv ja jb a0 b0 fr low
  have S : Setup data st fr := ⟨k0k, kD, dV, dX, hY, hK, d0, lv, ja, jb, a0, b0, low⟩
  by_cases c1 : Smaller st fr
  · exact h1 data st fr S c1
  by_cases c2 : Larger st fr
  · exact larger_goal amp wit nr sr data st fr S c1 c2
  · exact threeShifts_goal h3 data st fr S c1 c2

/-- `SmallerFirst` asks nothing beyond `JointTrace` (it is `JointTrace` under case 1's condition). -/
theorem smallerFirst_of (tr : JointTrace) : SmallerFirst := by
  intro P v X V r n D l H k data Y kk st fr S _
  exact tr data S.k0k S.kD S.dV S.dX st S.hY S.hK S.d0 S.lv S.ja S.jb S.a0 S.b0 fr S.low

/-- **`Leaf_jointmove.JointLanding`** through `Leaf_jointlanding.jointLanding`. -/
theorem jointLanding (h1 : SmallerFirst) (amp : PairAmp) (wit : Witness) (nr : NoRun)
    (sr : ShortRun) (h3 : ThreeShifts) : Leaf_jointmove.JointLanding :=
  Leaf_jointlanding.jointLanding (jointTrace h1 amp wit nr sr h3)

/-- **`CWDouble.JointMove`** under the case inputs. -/
theorem jointMove (h1 : SmallerFirst) (amp : PairAmp) (wit : Witness) (nr : NoRun)
    (sr : ShortRun) (h3 : ThreeShifts) : CWDouble.JointMove :=
  Leaf_jointlanding.jointMove (jointTrace h1 amp wit nr sr h3)

#print axioms stage_core
#print axioms stage_grid
#print axioms core_grid
#print axioms run_le
#print axioms crossed_lag
#print axioms count3
#print axioms threeShifts_goal
#print axioms larger_goal
#print axioms jointTrace
#print axioms smallerFirst_of
#print axioms jointLanding
#print axioms jointMove

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointtrace

module

public import Fusible.LeafCol33E

@[expose] public section

/-!
# `LeafLegCross` · order 1 on an order crossing β > a

Col33T field 1' (`LeafCol33E`): order 1's top `(a, S^{i1} b)` reached at a precision
`P1 ≥ M + (j_B − i1)`. `LeafCol33E` proves it when `β ≤ a` (`leg1_of_larger`). Here `β > a`, the
argument's "ordinary legal fusion".

The structural fact: on a crossing every pair of the two runs is within one of each other
(`a < β < b + 1 ≤ a + 1`), so every lag is 0 and each midpoint is the plain fusion
`Y(x, z) = (x + z + 1)/2` (`proj_low`, by (10) at lag 0). That midpoint is symmetric, so the
order reversal is invisible: order 1 is a lattice walk on `pairY (S^i a) (S^j b)`.
* Leg A (the larger run at fixed β, `i = j_A … 0`): each step erases `b_{h(a)+i+2}` and keeps
  the precision (`xonebit_reach`), or is a reset at the floor q1.
* Leg B (the smaller run at the limit mate a, `j = j_B … 0`): each step erases `b_{h(b)+j+2}` and
  gains one place, since its source has the limit mate a (`S3Core.limit_midpoint`,
  `gain_pos_of_not_succ`); or it is a reset at `q1 + (j_B − j)`.
So the frame itself is reached at `P1 ≥ q1 + j_B ≥ M + j_B`: field 1' with `i1 = 0`.
`col33T_of_cross` builds `Col33T` from `Col33X` (Col33T's other fields plus the crossed leg).
-/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith Leaf_visitalign Leaf_walkplan Leaf_walkjump Leaf_planrowsj
open Leaf_planrowsk Leaf_steprows Leaf_rowcases Leaf_headlaggeo Leaf_col33 Leaf_col33e
noncomputable section

/-! ## 1. Arithmetic of the lag-0 midpoint -/

/-- The lag-0 midpoint of two run points: the plain fusion `(x + z + 1)/2`. -/
def pairY (x z : ℚ) : ℚ := (x + z + 1) / 2

/-- A run stays within one of its core: `S^j x < x + 1`. -/
theorem xsj_lt (x : ℚ) (j : ℕ) : Splits.sj x j < x + 1 := by
  unfold Splits.sj
  have h1 : (0 : ℚ) < 2 / 2 ^ j := by positivity
  have h2 : (1 : ℚ) ≤ 2 ^ hmax x := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℚ) ^ (hmax x + 1) = 2 * 2 ^ hmax x := by rw [pow_succ]; ring
  have h4 : ((2 : ℚ) - 2 / 2 ^ j) / (2 : ℚ) ^ (hmax x + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

theorem pairY_fus {x z : ℚ} (fx : IsFusible x) (fz : IsFusible z) (h : |x - z| < 1) :
    IsFusible (pairY x z) :=
  IsFusible.fuse x z fx fz h

theorem pairY_hmax {x z : ℚ} (fx : IsFusible x) (fz : IsFusible z) (h : |x - z| < 1) :
    max (hmax x) (hmax z) + 1 ≤ hmax (pairY x z) :=
  le_hmax (FusH.fuse x z _ _ (fusH_hmax fx) (fusH_hmax fz) h)

/-- Larger-run step: `Y(S^{i+1} x, z) − b_{h(x)+i+2} = Y(S^i x, z)`. -/
theorem pairY_stepL (x z : ℚ) (i : ℕ) :
    pairY (Splits.sj x (i + 1)) z - bit (hmax x + i + 2) = pairY (Splits.sj x i) z := by
  rw [Leaf_steprows.sj_step, show hmax x + i + 2 = (hmax x + i + 1) + 1 by omega,
    Theorem6.bit_succ (hmax x + i + 1)]
  unfold pairY
  ring

/-- Smaller-run step: `Y(x, S^{j+1} z) − b_{h(z)+j+2} = Y(x, S^j z)`. -/
theorem pairY_stepR (x z : ℚ) (j : ℕ) :
    pairY x (Splits.sj z (j + 1)) - bit (hmax z + j + 2) = pairY x (Splits.sj z j) := by
  rw [Leaf_steprows.sj_step, show hmax z + j + 2 = (hmax z + j + 1) + 1 by omega,
    Theorem6.bit_succ (hmax z + j + 1)]
  unfold pairY
  ring

/-- **Lag 0 below one** ((10) at lag 0, `S3Project.first_low`): if `a < b + 1` the projection
has lag 0, `b ≤ a`, witness `b + 1`, and midpoint `(a + b + 1)/2`. -/
theorem proj_low {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (pr : S3Project.Projection b a s N) (NP : N ≤ P) (low : a < b.val + 1) :
    s = 0 ∧ b.val ≤ a ∧ (a + N) / 2 = pairY a b.val := by
  have s0 : s = 0 := by
    by_contra hs
    have h : b.val + 1 ≤ a := pr.1.2 0 (Nat.pos_of_ne_zero hs)
    linarith
  subst s0
  have ba : b.val ≤ a := pr.2.2.2.1
  have Ne := S3Project.first_low ih pr.2.1 NP low
  refine ⟨rfl, ba, ?_⟩
  rw [Ne]
  unfold pairY
  ring

/-! ## 2. One erasure from a reach -/

/-- **One-bit erasure from a reach** (`one_segment`): from a reach of y at p, if
`y − b_c = y'` with c on y's grid (the last digit, `EraseAt`) and `c ≤ h(y) + 1` (aligned by the
visit bound), then y' is reached at `h(y') + 1 + (p − c)`, the count kept. -/
theorem xonebit_reach {v y y' : ℚ} {n p d c : ℕ} (fy : IsFusible y) (fy' : IsFusible y')
    (one : 1 ≤ y') (e : y - bit c = y') (al : c ≤ hmax y + 1) (er : EraseAt y c)
    (r : Reach v n y p d) : Reach v n y' (hmax y' + 1 + (p - c)) d := by
  obtain ⟨d1, m, t1, dd, pp⟩ := r
  have ch := Leaf_twoarmwalk.one_segment (p := hmax y + 1 + m) (I := 0) fy er.1 (by omega)
    er.2 fy' one (by rw [Leaf_runarith.sj_zero]; exact e)
  obtain ⟨d2, n2, t2, -, qq⟩ := seg_of_chain ch m le_rfl
  exact ⟨d1 + d2, n2, t1.append t2, by omega, by omega⟩

/-- Downward induction along a run. -/
theorem xdown {j : ℕ} {Q : ℕ → Prop} (top : Q j) (step : ∀ i < j, Q (i + 1) → Q i) :
    ∀ i ≤ j, Q i := by
  have key : ∀ t, ∀ i, i + t = j → Q i := by
    intro t
    induction t with
    | zero => intro i h; have e : i = j := by omega
              rw [e]; exact top
    | succ t ih => intro i h; exact step i (by omega) (ih (i + 1) (by omega))
  intro i hi
  exact key (j - i) i (by omega)

/-! ## 3. The crossed walk -/

/-- **Order 1 on a crossing, on the midpoints** ("Removing the larger run leaves
the witness fixed or uses ordinary legal fusion": "the second run
with fixed limit mate gains at least one per departure"). Cores `a ≥ b` with a a limit, runs to
`α = S^{j_A} a` and `β = S^{j_B} b`, crossing `a < β`. From a reach of `Y(α, β)` at q1: leg A
removes the larger run at fixed β (each step one-bit or a reset at ≥ q1), then leg B removes the
smaller run at the limit mate a (each step one-bit, gaining one place, or a reset at
`q1 + (j_B − j)`). The end `Y(a, b)` is reached at `≥ q1 + j_B`. -/
theorem cross_walk {P v : ℚ} {n : ℕ} (ih : IH P) {a b : ℚ} {jA jB q1 c1 : ℕ}
    (la : Limit a) (fb : IsFusible b) (a1 : 1 ≤ a) (ba : b ≤ a)
    (cross : a < Splits.sj b jB) (aP : a + 1 ≤ P) (rL rB : ℕ → ℕ)
    (lStep : ∀ i < jA, ¬ EraseAt (pairY (Splits.sj a (i + 1)) (Splits.sj b jB)) (hmax a + i + 2) →
      (∃ c, Reach v n (pairY (Splits.sj a i) (Splits.sj b jB)) (rL i) c) ∧ q1 ≤ rL i)
    (bStep : ∀ j < jB, ¬ EraseAt (pairY a (Splits.sj b (j + 1))) (hmax b + j + 2) →
      (∃ c, Reach v n (pairY a (Splits.sj b j)) (rB j) c) ∧ q1 + (jB - j) ≤ rB j)
    (r0 : Reach v n (pairY (Splits.sj a jA) (Splits.sj b jB)) q1 c1) :
    ∃ P1, q1 + jB ≤ P1 ∧ ∃ c, Reach v n (pairY a b) P1 c := by
  have fa : IsFusible a := la.1
  have hβ : Splits.sj b jB < b + 1 := xsj_lt b jB
  -- leg A: the pairs `(S^i a, β)` are within one
  have legA : ∀ i, |Splits.sj a i - Splits.sj b jB| < 1 := by
    intro i
    have h1 := xsj_lt a i
    have h2 := S3Core.sj_ge a i
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  -- leg B: the pairs `(a, S^j b)` are within one
  have legB : ∀ j, |a - Splits.sj b j| < 1 := by
    intro j
    have h1 := xsj_lt b j
    have h2 := S3Core.sj_ge b j
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have fA : ∀ i, IsFusible (pairY (Splits.sj a i) (Splits.sj b jB)) := fun i =>
    pairY_fus (fus_sj fa i) (fus_sj fb jB) (legA i)
  have fB : ∀ j, IsFusible (pairY a (Splits.sj b j)) := fun j =>
    pairY_fus fa (fus_sj fb j) (legB j)
  have oneA : ∀ i, 1 ≤ pairY (Splits.sj a i) (Splits.sj b jB) := by
    intro i
    have := S3Core.sj_ge a i
    have := S3Core.sj_ge b jB
    unfold pairY
    linarith
  have oneB : ∀ j, 1 ≤ pairY a (Splits.sj b j) := by
    intro j
    have := S3Core.sj_ge b j
    unfold pairY
    linarith
  have hA : ∀ i, hmax a + i + 1 ≤ hmax (pairY (Splits.sj a i) (Splits.sj b jB)) := by
    intro i
    have h := pairY_hmax (fus_sj fa i) (fus_sj fb jB) (legA i)
    have m := le_max_left (hmax (Splits.sj a i)) (hmax (Splits.sj b jB))
    have e := hmax_sj fa i
    omega
  have hB : ∀ j, hmax b + j + 1 ≤ hmax (pairY a (Splits.sj b j)) := by
    intro j
    have h := pairY_hmax fa (fus_sj fb j) (legB j)
    have m := le_max_right (hmax a) (hmax (Splits.sj b j))
    have e := hmax_sj fb j
    omega
  -- leg A: the larger run at fixed β keeps the floor q1
  have walkA := xdown (j := jA)
    (Q := fun i => ∃ p, q1 ≤ p ∧ ∃ c, Reach v n (pairY (Splits.sj a i) (Splits.sj b jB)) p c)
    ⟨q1, le_rfl, c1, r0⟩ (by
      intro i hi ⟨p, hp, c, re⟩
      by_cases er : EraseAt (pairY (Splits.sj a (i + 1)) (Splits.sj b jB)) (hmax a + i + 2)
      · have h1 := hA (i + 1)
        have h0 := hA i
        refine ⟨_, ?_, c, xonebit_reach (fA (i + 1)) (fA i) (oneA i) (pairY_stepL a _ i)
          (by omega) er re⟩
        omega
      · obtain ⟨⟨c', re'⟩, hr⟩ := lStep i hi er
        exact ⟨rL i, hr, c', re'⟩)
  obtain ⟨pA, hpA, cA, reA⟩ := walkA 0 (Nat.zero_le _)
  rw [Leaf_runarith.sj_zero] at reA
  -- leg B: the smaller run at the limit mate a gains one place per step
  have walkB := xdown (j := jB)
    (Q := fun j => ∃ p, q1 + (jB - j) ≤ p ∧ ∃ c, Reach v n (pairY a (Splits.sj b j)) p c)
    ⟨pA, by omega, cA, reA⟩ (by
      intro j hj ⟨p, hp, c, re⟩
      by_cases er : EraseAt (pairY a (Splits.sj b (j + 1))) (hmax b + j + 2)
      · have h1 := hB (j + 1)
        have h0 := hB j
        -- the source has the limit mate a: not a successor
        have z1 := xsj_lt b (j + 1)
        have z2 := sj_le_sj b (show j + 1 ≤ jB from hj)
        have legz : |Splits.sj b (j + 1) - a| < 1 := by
          rw [abs_sub_comm]; exact legB (j + 1)
        have YP : (Splits.sj b (j + 1) + a + 1) / 2 ≤ P := by linarith
        have lm := S3Core.limit_midpoint ih YP (InteriorPrefix.nil _) legz
          (fus_sj fb (j + 1)) la
        have ns : ¬ IsSucc (pairY a (Splits.sj b (j + 1))) := by
          rw [show pairY a (Splits.sj b (j + 1)) = (Splits.sj b (j + 1) + a + 1) / 2 by
            unfold pairY; ring]
          exact lm.2.2
        have e := pairY_stepR a b j
        have g := gain_pos_of_not_succ (c := hmax b + j + 2) (fB j) (by linarith) (by omega) ns
        refine ⟨_, ?_, c, xonebit_reach (fB (j + 1)) (fB j) (oneB j) e
          (by omega) er re⟩
        omega
      · obtain ⟨⟨c', re'⟩, hr⟩ := bStep j hj er
        exact ⟨rB j, hr, c', re'⟩)
  obtain ⟨pB, hpB, cB, reB⟩ := walkB 0 (Nat.zero_le _)
  rw [Leaf_runarith.sj_zero] at reB
  exact ⟨pB, by omega, cB, reB⟩

section Frames
variable {P v X V : ℚ} {H k : ℕ}

/-- **The crossed leg's step data**: per step of order 1 on a
crossing, the one-bit erasure (`EraseAt` of the source midpoint at the run's bit), or else a
reset at its floor — q1 on the larger run (as `Leg1.lStep`), `q1 + (j_B − j)` on the smaller run
at the limit mate (as `Col33T.s1Step`). The resets are field 4 (ResetReach). -/
structure LegX (fr : Frame P v X V H k) (n : ℕ) (q1 : ℕ) where
  rL : ℕ → ℕ
  lStep : ∀ i < fr.cA.j,
    ¬ EraseAt (pairY (Splits.sj fr.cA.core (i + 1)) (Splits.sj fr.cB.core fr.cB.j))
      (hmax fr.cA.core + i + 2) →
    (∃ c, Reach v n (pairY (Splits.sj fr.cA.core i) (Splits.sj fr.cB.core fr.cB.j)) (rL i) c) ∧
      q1 ≤ rL i
  rB : ℕ → ℕ
  bStep : ∀ j < fr.cB.j,
    ¬ EraseAt (pairY fr.cA.core (Splits.sj fr.cB.core (j + 1))) (hmax fr.cB.core + j + 2) →
    (∃ c, Reach v n (pairY fr.cA.core (Splits.sj fr.cB.core j)) (rB j) c) ∧
      q1 + (fr.cB.j - j) ≤ rB j

/-- **A crossing frame has lag 0** and its midpoint is the plain fusion `(a + b + 1)/2`. -/
theorem frame_cross_low {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) (cross : fr.cA.core < Splits.sj fr.cB.core fr.cB.j) :
    fr.s = 0 ∧ fr.cB.core ≤ fr.cA.core ∧ fr.Y = pairY fr.cA.core fr.cB.core := by
  have low : fr.cA.core < fr.cB.core + 1 := cross.trans (xsj_lt _ _)
  have NP : fr.N ≤ P := by
    have h1 := vN_le (toV fr)
    have h2 := Leaf_headrow.core_le_stage fr.cA
    have h3 := fr.cA.stage_le
    have h4 := data.cut
    change fr.N ≤ fr.cA.core + 1 at h1
    linarith
  exact proj_low data.ih fr.proj NP low

/-- **Order 1 on a crossing** (Col33T field 1' when `β > a`). The entry and the lowering γ → β reach `R0 = (α, β)` at q1. Then the larger
run at fixed β and the smaller run at the limit mate a reach the frame `(a, b)` itself at
`P1 ≥ q1 + j_B`. -/
theorem legx_reach {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {x : ℚ} {g p0 d0 q1 c1 : ℕ} {E R0 : VFrame}
    (fx : IsFusible x) (x1 : 1 ≤ x) (xv : x ≤ v) (gx : EnxLimit.Grid x g) (gM : g ≤ M v n)
    (chain : Chain x (M v n) E.Y p0 d0) (lower : JWalk v n E p0 d0 R0 q1 c1)
    (R0a : R0.a = Splits.sj fr.cA.core fr.cA.j) (R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j)
    (cross : fr.cA.core < R0.b.val) (lg : LegX fr n q1) :
    ∃ P1, q1 + fr.cB.j ≤ P1 ∧ ∃ c, Reach v n fr.Y P1 c := by
  rw [R0b] at cross
  obtain ⟨-, ba, hY⟩ := frame_cross_low data fr cross
  have la : Limit fr.cA.core := fr.cA.limit
  have fb : IsFusible fr.cB.core := fr.cB.limit.1
  have st := fr.cA.stage_le
  have run := fr.cA.run
  have cs := Leaf_headrow.core_le_stage fr.cA
  have cut := data.cut
  -- the stage frame (α, β) has lag 0 too
  have r0 := jwalk_reach lower (reach_entry data.fv n fx x1 xv gx gM chain)
  have lowR : R0.a < R0.b.val + 1 := by
    rw [R0a, R0b]
    have := xsj_lt fr.cA.core fr.cA.j
    linarith
  have NPR : R0.N ≤ P := by
    have h1 := vN_le R0
    rw [R0a, run] at h1
    linarith
  obtain ⟨-, -, hR⟩ := proj_low data.ih R0.proj NPR lowR
  have eR : R0.Y = pairY (Splits.sj fr.cA.core fr.cA.j) (Splits.sj fr.cB.core fr.cB.j) := by
    rw [← R0a, ← R0b]; exact hR
  rw [eR] at r0
  obtain ⟨P1, hP1, c, re⟩ := cross_walk data.ih la fb (WalkAdapter.core_one fr.cA) ba cross (by linarith) lg.rL lg.rB lg.lStep lg.bStep r0
  rw [← hY] at re
  exact ⟨P1, hP1, c, re⟩

/-- `Unit1T` only asks lower bounds of its first floor. -/
theorem unit1T_mono (fr : Frame P v X V H k) {n D F1 F1' P2 q1 c1 : ℕ} (h : F1 ≤ F1')
    (u : Unit1T fr n D F1 P2 q1 c1) : Unit1T fr n D F1' P2 q1 c1 := by
  unfold Unit1T at u ⊢
  obtain ⟨h1 | h1 | h1, h2⟩ := u
  · exact ⟨Or.inl ⟨h1.1.trans h, h1.2⟩, h2⟩
  · exact ⟨Or.inr (Or.inl h1), h2⟩
  · exact ⟨Or.inr (Or.inr ⟨h1.1.trans h, h1.2⟩), h2⟩

/-- **Col33T on a crossing**: Col33T's fields other than order 1
(entry, lowering, order 2, field 3), the crossing `a < β`, the crossed leg's step data, and the
`e = 1` margins with order 1's floor at `q1 + j_B` (the floor `legx_reach` certifies). -/
structure Col33X (fr : Frame P v X V H k) (n D : ℕ) (e : ℤ) where
  x : ℚ
  g : ℕ
  E : VFrame
  p0 : ℕ
  d0 : ℕ
  fx : IsFusible x
  x1 : 1 ≤ x
  xv : x ≤ v
  gx : EnxLimit.Grid x g
  gM : g ≤ M v n
  chain : Chain x (M v n) E.Y p0 d0
  R0 : VFrame
  R0a : R0.a = Splits.sj fr.cA.core fr.cA.j
  R0b : R0.b.val = Splits.sj fr.cB.core fr.cB.j
  q1 : ℕ
  c1 : ℕ
  lower : JWalk v n E p0 d0 R0 q1 c1
  hq1 : M v n ≤ q1
  G : ℕ → VFrame
  hGa : ∀ i ≤ fr.cB.j, (G i).a = fr.cA.stage
  hGb : ∀ i ≤ fr.cB.j, (G i).b.val = Splits.sj fr.cB.core i
  rS : ℕ → ℕ
  rA : ℕ → ℕ
  sStep : ∀ i < fr.cB.j, ¬ OneS fr G i → (∃ c, Reach v n (G i).Y (rS i) c) ∧ q1 ≤ rS i ∧
    (G i).s + S3Core.clock k fr.cB.p fr.cB.i ≤ rS i
  topLag : fr.N ≤ v → (G fr.cB.j).s + S3Core.clock k fr.cB.p fr.cB.i ≤ q1
  aStep : ∀ i < fr.cA.j, ¬ OneA fr i → (∃ c, Reach v n (yA fr i) (rA i) c) ∧
    posPrec fr.cB.j q1 (fS fr G rS) 0 + (fr.cA.j - i) ≤ rA i
  cross : fr.cA.core < R0.b.val
  leg : LegX fr n q1
  eCase : e ≤ 0 ∨
    (e = 1 ∧ Unit1T fr n D (q1 + fr.cB.j) (posPrec fr.cB.j q1 (fS fr G rS) 0) q1 c1)

/-- **The crossing gives Col33T** with `i1 = 0`: order 1 reaches the frame itself at
`P1 ≥ q1 + j_B ≥ M + j_B`, so field 1' (`leg1`, `o1`) holds and `s1Step` is vacuous. -/
def Col33X.toT {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    {fr : Frame P v X V H k} {e : ℤ} (c : Col33X fr n D e) : Col33T fr n D e where
  x := c.x
  g := c.g
  E := c.E
  p0 := c.p0
  d0 := c.d0
  fx := c.fx
  x1 := c.x1
  xv := c.xv
  gx := c.gx
  gM := c.gM
  chain := c.chain
  R0 := c.R0
  R0a := c.R0a
  R0b := c.R0b
  q1 := c.q1
  c1 := c.c1
  lower := c.lower
  hq1 := c.hq1
  G := c.G
  hGa := c.hGa
  hGb := c.hGb
  rS := c.rS
  rA := c.rA
  sStep := c.sStep
  topLag := c.topLag
  aStep := c.aStep
  i1 := 0
  hi1 := Nat.zero_le _
  Hm := fun _ => toV fr
  hHa := fun _ _ => rfl
  hHb := fun i hi => by
    obtain rfl : i = 0 := by omega
    exact (Leaf_runarith.sj_zero _).symm
  P1 := Classical.choose (legx_reach data fr c.fx c.x1 c.xv c.gx c.gM c.chain c.lower
    c.R0a c.R0b c.cross c.leg)
  leg1 := (Classical.choose_spec (legx_reach data fr c.fx c.x1 c.xv c.gx c.gM c.chain c.lower
    c.R0a c.R0b c.cross c.leg)).2
  o1 := by
    have h := (Classical.choose_spec (legx_reach data fr c.fx c.x1 c.xv c.gx c.gM c.chain
      c.lower c.R0a c.R0b c.cross c.leg)).1
    have hq := c.hq1
    omega
  rS1 := fun _ => 0
  s1Step := fun i hi => absurd hi (Nat.not_lt_zero _)
  eCase := by
    have h := (Classical.choose_spec (legx_reach data fr c.fx c.x1 c.xv c.gx c.gM c.chain
      c.lower c.R0a c.R0b c.cross c.leg)).1
    rcases c.eCase with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, unit1T_mono fr (by omega) h2⟩

/-- `Col33X` gives `Col33T` (the form `RowCasesT` asks). -/
theorem col33T_of_cross {r : ℚ} {n D l : ℕ} (data : Integration.Local P v X V r n D l H)
    (fr : Frame P v X V H k) {e : ℤ} (c : Col33X fr n D e) : Nonempty (Col33T fr n D e) :=
  ⟨c.toT data⟩

end Frames

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.xsj_lt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.pairY_stepL
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.pairY_stepR
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.proj_low
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.xonebit_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.cross_walk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.frame_cross_low
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.legx_reach
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.unit1T_mono
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross.col33T_of_cross

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_legcross

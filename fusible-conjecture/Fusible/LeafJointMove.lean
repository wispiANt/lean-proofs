-- `LeafJointMove`: the joint two-limit move for any
-- walk start, and the double move at the head.
module

public import Fusible.ColumnWalk2

@[expose] public section

/-! The leaf `CWDouble.JointMove` is stated for the walk start `R = R_{k+1}` only, so
`CWDouble.double_proved` cannot serve the head double move `CWCarryTop.HeadDouble`, whose walk
starts at the head cell over v. The argument never reads the start: a move continues
the walk from the cell it is visiting. This module:

* states the joint move for any start (`JointMoveAt`) and proves it from the move seen from the
  walk's own current cell (`JointLanding`), by putting the earlier trace in front
  (`visit_rebase`); the two are equivalent (`landing_of_at`), so the any-start form asks nothing
  beyond the argument;
* proves `CWDouble.JointMove` from it, and `CWCarryTop.HeadDouble` through the ordering argument of
  `CWDouble.double_proved` run at any start (`double_at`), which also needs the one-side move at any
  start (`OneMoveAt`, the sibling one-move leaf);
* proves the clock arithmetic: in the joint case
  `m_A = s + m_B = K` or `{m_A, s + m_B} = {K, K+1}` (`joint_clocks`);
* plugs the result into `ColumnWalk2` (`columnWalk_joint`, `walk_joint`).

The landing itself (smaller reset first, larger reset to the pair, or the three
shifts with the rank-two landing) stays the named input `JointLanding`. Nothing is restated:
states are changed only through `CWCarryTop.revisit`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointmove
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open CWDouble
noncomputable section

/-! ## A move from the current cell, for any start -/

/-- The walk seen from the cell it is visiting: the visit of Y at index kk, at time 0. -/
theorem visit_self (v Y : ℚ) (kk : ℕ) : Visit v (cellR Y kk) Y (hmax Y + 1 + kk) 0 :=
  ⟨cellR Y kk, 0, 0, 0, kk, .nil _, .nil _, rfl, by simp, Or.inl rfl⟩

/-- Every visit is at some index kk of its cell. -/
theorem visit_index {v R Y : ℚ} {K : ℕ} {d0 : ℤ} (w : Visit v R Y K d0) :
    ∃ kk : ℕ, K = hmax Y + 1 + kk := by
  obtain ⟨-, -, -, -, kk, -, -, hK, -⟩ := w
  exact ⟨kk, hK⟩

/-- **Putting the earlier trace in front.** A visit of Y from R at index kk, followed by a
real visit of Y' from the cell of Y, is a visit of Y' from R; the elapsed times add. -/
theorem visit_rebase {v R Y Y' : ℚ} {K K' kk : ℕ} {d0 d0' : ℤ} (w : Visit v R Y K d0)
    (hK : K = hmax Y + 1 + kk) (w' : Visit v (cellR Y kk) Y' K' d0') (re : 0 ≤ d0') :
    Visit v R Y' K' (d0 + d0') := by
  obtain ⟨d', kk', t', hK', hd'⟩ := ColumnWalkCore.Visit.real w' re
  obtain ⟨x0, h, d, q, kk1, t1, t2, hK1, hd, hh⟩ := w
  have e : kk1 = kk := by omega
  subst e
  exact ⟨x0, h, d + d', q, kk', t1, t2.append t', hK', by rw [hd, hd']; push_cast; ring, hh⟩

section Rebase
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ}

/-- The same state with the walk restarted at its own cell, at time 0. -/
def here (st : State P v X V H k R) {kk : ℕ} (hK : st.K = hmax st.Y + 1 + kk) :
    State P v X V H k (cellR st.Y kk) :=
  CWCarryTop.revisit st (cellR st.Y kk) st.K 0 (by rw [hK]; exact visit_self v st.Y kk)

/-- A state reached from the current cell of `st`, read again from the start of `st`. -/
def back (st : State P v X V H k R) {kk : ℕ} (hK : st.K = hmax st.Y + 1 + kk) {k' : ℕ}
    (st' : State P v X V H k' (cellR st.Y kk)) (re : st'.Real) : State P v X V H k' R :=
  CWCarryTop.revisit st' R st'.K (st.d0 + st'.d0) (visit_rebase st.visit hK st'.visit re)

theorem here_τ (st : State P v X V H k R) {kk : ℕ} (hK : st.K = hmax st.Y + 1 + kk) :
    (here st hK).τ = st.τ - st.d0 := by
  unfold here; rw [CWCarryTop.revisit_τ]; ring

theorem back_τ (st : State P v X V H k R) {kk : ℕ} (hK : st.K = hmax st.Y + 1 + kk) {k' : ℕ}
    (st' : State P v X V H k' (cellR st.Y kk)) (re : st'.Real) :
    (back st hK st' re).τ = st'.τ + st.d0 := by
  unfold back; rw [CWCarryTop.revisit_τ]; ring

theorem back_A0 (st : State P v X V H k R) {kk : ℕ} (hK : st.K = hmax st.Y + 1 + kk) {k' : ℕ}
    (st' : State P v X V H k' (cellR st.Y kk)) (re : st'.Real) :
    (back st hK st' re).A0 = st'.A0 := by
  unfold back; rw [CWCarryTop.revisit_A0]; ring

theorem back_B0 (st : State P v X V H k R) {kk : ℕ} (hK : st.K = hmax st.Y + 1 + kk) {k' : ℕ}
    (st' : State P v X V H k' (cellR st.Y kk)) (re : st'.Real) :
    (back st hK st' re).B0 = st'.B0 := by
  unfold back; rw [CWCarryTop.revisit_B0]; ring

theorem back_real (st : State P v X V H k R) (r0 : st.Real) {kk : ℕ}
    (hK : st.K = hmax st.Y + 1 + kk) {k' : ℕ} (st' : State P v X V H k' (cellR st.Y kk))
    (re : st'.Real) : (back st hK st' re).Real :=
  show 0 ≤ st.d0 + st'.d0 from add_nonneg r0 re

end Rebase

/-! ## The joint move -/

/-- **Double step, joint case, seen from the current cell.** The walk is
read from the cell it is visiting (the cell over Y at index kk, time 0). Both roofs drop one tick
between columns k and k+1 (k < D); both stages are limits (`j_A = j_B = 0`) and the margins are
(0,0) or (−1,0) with −1 on an eligible core. The smaller reset first,
the larger reset to the pair, or the three shifts with the rank-two
landing give a real visit at column k+1 with both margins at least zero
after the increment and τ larger by one. This is `CWDouble.JointMove` at the start `cellR Y kk`. -/
def JointLanding : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  roof (V - bit H) (k+1) + bit (k+1) = roof (V - bit H) k →
  roof (X + bit H) (k+1) + bit (k+1) = roof (X + bit H) k →
  ∀ {Y : ℚ} {kk : ℕ} (st : State P v X V H k (cellR Y kk)), st.Y = Y →
    st.K = hmax Y + 1 + kk → st.d0 = 0 →
    st.Level 0 → st.cA.j = 0 → st.cB.j = 0 → st.A0 ≤ 0 → st.B0 ≤ 0 →
  ∃ st' : State P v X V H (k+1) (cellR Y kk), st'.Real ∧ 0 ≤ st'.A0 ∧ 0 ≤ st'.B0 ∧
    st.τ + 1 ≤ st'.τ

/-- **Double step, joint case, any walk start.** `CWDouble.JointMove` with
the start R free; R = R_{k+1} is the ordinary walk, R = cellR v q the head. -/
def JointMoveAt : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  roof (V - bit H) (k+1) + bit (k+1) = roof (V - bit H) k →
  roof (X + bit H) (k+1) + bit (k+1) = roof (X + bit H) k →
  ∀ {R : ℚ} (st : State P v X V H k R), st.Real → st.Level 0 → st.cA.j = 0 → st.cB.j = 0 →
    st.A0 ≤ 0 → st.B0 ≤ 0 →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ 0 ≤ st'.A0 ∧ 0 ≤ st'.B0 ∧ st.τ + 1 ≤ st'.τ

/-- **The joint move at any start, from the landing.** -/
theorem jointMoveAt (land : JointLanding) : JointMoveAt := by
  intro P v X V r n D l H k data k0k kD dV dX R st re lv ja jb a0 b0
  obtain ⟨kk, hK⟩ : ∃ kk : ℕ, st.K = hmax st.Y + 1 + kk := visit_index st.visit
  obtain ⟨s1, r1, a1, b1, t1⟩ :=
    land data k0k kD dV dX (here st hK) rfl hK rfl lv ja jb a0 b0
  refine ⟨back st hK s1 r1, back_real st re hK s1 r1, ?_, ?_, ?_⟩
  · rw [back_A0]; exact a1
  · rw [back_B0]; exact b1
  · rw [back_τ]; rw [here_τ] at t1; linarith

/-- The converse: the landing is the joint move at the start `cellR Y kk`. So `JointMoveAt` asks
exactly what the move from the current cell gives, for every start. -/
theorem landing_of_at (joint : JointMoveAt) : JointLanding := by
  intro P v X V r n D l H k data k0k kD dV dX Y kk st _ _ d0 lv ja jb a0 b0
  exact joint data k0k kD dV dX st (show 0 ≤ st.d0 by rw [d0]) lv ja jb a0 b0

/-- **`CWDouble.JointMove`, PROVED UNDER `JointLanding`.** -/
theorem jointMove (land : JointLanding) : CWDouble.JointMove := by
  intro P v X V r n D l H k data k0k kD dV dX R _ st re lv ja jb a0 b0
  exact jointMoveAt land data k0k kD dV dX st re lv ja jb a0 b0

/-- **The joint case is exactly the argument's.** With `j_A = j_B = 0`
and level 0 with both margins at most zero: `m_A = s + m_B = K`, or `{m_A, s + m_B} = {K, K+1}`
with the side at `K+1` (margin −1) on an eligible core. -/
theorem joint_clocks {P v X V : ℚ} {H k : ℕ} {R : ℚ} (st : State P v X V H k R)
    (lv : st.Level 0) (ja : st.cA.j = 0) (jb : st.cB.j = 0) (a0 : st.A0 ≤ 0) (b0 : st.B0 ≤ 0) :
    (st.mA = st.K ∧ st.s + st.mB = st.K) ∨
    (st.mA = st.K + 1 ∧ st.s + st.mB = st.K ∧ S3Core.Eligible st.cA.core) ∨
    (st.mA = st.K ∧ st.s + st.mB = st.K + 1 ∧ S3Core.Eligible st.cB.core) := by
  have hA : st.A0 = (st.K : ℤ) - st.mA := by
    show (st.K : ℤ) - st.mA - st.cB.j = _
    rw [jb]; push_cast; ring
  have hB : st.B0 = (st.K : ℤ) - st.s - st.mB := by
    show (st.K : ℤ) - st.s - st.mB - st.cA.j = _
    rw [ja]; push_cast; ring
  unfold ColumnWalkCore.State.Level at lv
  rw [hA, hB] at lv
  rw [hA] at a0
  rw [hB] at b0
  rcases lv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases h : (st.mA : ℤ) = st.K
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, h3⟩)
  · by_cases h : (st.s : ℤ) + st.mB = st.K
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)

/-! ## The double move at any start, and at the head -/

/-- **Double step, one side, any walk start.**
`CWDouble.OneMove` with the start R free. This is the sibling one-move leaf; it is needed here
only for the head double move. -/
def OneMoveAt : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.Real → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∃ m' : Mid P v x y (k+1) gy (k+1) R,
    m'.Real ∧ m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ

theorem oneMove_of_at (one : OneMoveAt) : CWDouble.OneMove := by
  intro P v X V r n D l H k data k0k kD x y arms dx gy hgy R _ m re c
  exact one data k0k kD arms dx hgy m re c

/-- `ColumnWalkCore.Double` with the walk start R free. -/
def DoubleAt : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + 2 * bit (k+1) =
    roof (V - bit H) k + roof (X + bit H) k →
  ∀ {R : ℚ} (st : State P v X V H k R) (e : ℤ), 0 ≤ e → e ≤ 1 → st.Real → st.Level e →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level e ∧ st.τ + 1 ≤ st'.τ

/-- `CWDouble.move_two` at any start: the same proof with `OneMoveAt`. -/
theorem move_two_at (one : OneMoveAt) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (k0k : k0 v n D ≤ k) (kD : k < D) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) (dy : roof y (k+1) + bit (k+1) = roof y k)
    {R : ℚ} (m : Mid P v x y k k (k+1) R) (re : m.Real)
    (c1 : Cond m.jx m.jy m.mx m.my m.ex m.ey) (c2 : Cond2 m.jy (m.my + 1) (m.mx + 1) m.ey) :
    ∃ m2 : Mid P v x y (k+1) (k+1) (k+1) R,
      m2.Real ∧ m.mx + 2 ≤ m2.mx ∧ m.my + 2 ≤ m2.my ∧ m.τ + 2 ≤ m2.τ := by
  obtain ⟨m1, re1, hx1, hy1, ht1⟩ := one data k0k kD arms dx (Or.inl rfl) m re c1
  obtain ⟨sj, se⟩ := CWDouble.y_stable m m1
  have arms' : (y = V - bit H ∧ x = X + bit H) ∨ (y = X + bit H ∧ x = V - bit H) := by
    rcases arms with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have c2' : Cond m1.swap.jx m1.swap.jy m1.swap.mx m1.swap.my m1.swap.ex m1.swap.ey := by
    rw [Mid.swap_jx, Mid.swap_jy, Mid.swap_mx, Mid.swap_my, Mid.swap_ex, Mid.swap_ey, sj, se]
    exact CWDouble.cond2_mono c2 (by omega) (by omega)
  obtain ⟨m2, re2, hx2, hy2, ht2⟩ :=
    one data k0k kD arms' dy (Or.inr rfl) m1.swap ((Mid.swap_real m1).mpr re1) c2'
  rw [Mid.swap_mx] at hx2
  rw [Mid.swap_my] at hy2
  rw [Mid.swap_τ] at ht2
  refine ⟨m2.swap, (Mid.swap_real m2).mpr re2, ?_, ?_, ?_⟩
  · rw [Mid.swap_mx]; omega
  · rw [Mid.swap_my]; omega
  · rw [Mid.swap_τ]; omega

/-- **Double step at any start.** `CWDouble.double_proved`'s proof with the start R
free: the joint case by `JointMoveAt`, otherwise two single moves in a funded order. -/
theorem double_at (one : OneMoveAt) (joint : JointMoveAt) : DoubleAt := by
  intro P v X V r n D l H k data k0k kD drop R st e e0 e1 re lv
  obtain ⟨dF, dg⟩ := CWDouble.drop_one drop
  have lv0 := CWDouble.toMid_level st lv
  have t0 := CWDouble.toMid_τ st
  obtain ⟨lowa, lowb⟩ := CWDouble.lv_low lv0
  by_cases hj : (CWDouble.toMid st).jx = 0 ∧ (CWDouble.toMid st).jy = 0 ∧
      (CWDouble.toMid st).mx ≤ -1 ∧ (CWDouble.toMid st).my ≤ -1
  · obtain ⟨j1, j2, a1, b1⟩ := hj
    have e00 : e = 0 := by
      rcases lv0 with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega
    subst e00
    obtain ⟨cAj, cBj, A0le, B0le⟩ : st.cA.j = 0 ∧ st.cB.j = 0 ∧ st.A0 ≤ 0 ∧ st.B0 ≤ 0 := by
      rcases CWDouble.toMid_cases st with ⟨h1, h2, h3, h4, -, -⟩ | ⟨h1, h2, h3, h4, -, -⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨st', re', a', b', t'⟩ := joint data k0k kD dF dg st re lv cAj cBj A0le B0le
    exact ⟨st', re', Or.inl ⟨a', b'⟩, t'⟩
  · obtain ⟨m2, re2, ha2, hb2, ht2⟩ :
        ∃ m2 : Mid P v (V - bit H) (X + bit H) (k+1) (k+1) (k+1) R, m2.Real ∧
          (CWDouble.toMid st).mx + 2 ≤ m2.mx ∧ (CWDouble.toMid st).my + 2 ≤ m2.my ∧
          (CWDouble.toMid st).τ + 2 ≤ m2.τ := by
      rcases CWDouble.plan lv0 e0 hj with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact move_two_at one data k0k kD (Or.inl ⟨rfl, rfl⟩) dF dg (CWDouble.toMid st) re c1 c2
      · have c1' : Cond (CWDouble.toMid st).swap.jx (CWDouble.toMid st).swap.jy
            (CWDouble.toMid st).swap.mx (CWDouble.toMid st).swap.my
            (CWDouble.toMid st).swap.ex (CWDouble.toMid st).swap.ey := by
          rw [Mid.swap_jx, Mid.swap_jy, Mid.swap_mx, Mid.swap_my, Mid.swap_ex, Mid.swap_ey]
          exact c1
        have c2' : Cond2 (CWDouble.toMid st).swap.jy ((CWDouble.toMid st).swap.my + 1)
            ((CWDouble.toMid st).swap.mx + 1) (CWDouble.toMid st).swap.ey := by
          rw [Mid.swap_jy, Mid.swap_my, Mid.swap_mx, Mid.swap_ey]
          exact c2
        obtain ⟨m2, r2, a2, b2, t2⟩ := move_two_at one data k0k kD (Or.inr ⟨rfl, rfl⟩) dg dF
          (CWDouble.toMid st).swap re c1' c2'
        rw [Mid.swap_mx] at a2
        rw [Mid.swap_my] at b2
        rw [Mid.swap_τ] at t2
        refine ⟨m2.swap, (Mid.swap_real m2).mpr r2, ?_, ?_, ?_⟩
        · rw [Mid.swap_mx]; omega
        · rw [Mid.swap_my]; omega
        · rw [Mid.swap_τ]; omega
    refine ⟨CWDouble.ofMid m2, re2, ?_, ?_⟩
    · unfold ColumnWalkCore.State.Level
      rcases CWDouble.ofMid_margins m2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
    · rw [CWDouble.ofMid_τ]; omega

/-- **`CWCarryTop.HeadDouble` (at the head; used), PROVED UNDER `OneMoveAt` and `JointMoveAt`.** The head state is a real visit
(d₀ = 0) and `h(v)+n ≤ k` gives `k₀ ≤ k`. -/
theorem headDouble (one : OneMoveAt) (joint : JointMoveAt) : CWCarryTop.HeadDouble := by
  intro P v X V r n D l H k q data hk _ kD drop st e e0 e1 _ hd lv
  have k0k : k0 v n D ≤ k := by simp only [ColumnWalkCore.k0]; omega
  exact double_at one joint data k0k kD drop st e e0 e1 (show 0 ≤ st.d0 by rw [hd]) lv

/-! ## Plugged into `ColumnWalk2` -/

/-- `ColumnWalk2.columnWalk_leaves` with `JointMove` and `HeadDouble` discharged:
 on `InitialWalk`, `SuccStage`, `LimitMove`, `OneMoveAt`, `JointLanding`,
`HeadLimit` and `HeadAtL`. -/
theorem columnWalk_joint (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : OneMoveAt) (land : JointLanding)
    (hl : ColumnWalk2.HeadLimit) (atL : ColumnWalk2.HeadAtL) : WalkAdapter.ColumnWalk :=
  ColumnWalk2.columnWalk_leaves iw succ lim (oneMove_of_at one) (jointMove land) hl
    (headDouble one (jointMoveAt land)) atL

/-- **Walk** on the same leaves. -/
theorem walk_joint (iw : CWStart.InitialWalk) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : OneMoveAt) (land : JointLanding)
    (hl : ColumnWalk2.HeadLimit) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  ColumnWalk2.walk_leaves iw succ lim (oneMove_of_at one) (jointMove land) hl
    (headDouble one (jointMoveAt land)) atL

#print axioms visit_self
#print axioms visit_rebase
#print axioms here_τ
#print axioms back_τ
#print axioms jointMoveAt
#print axioms landing_of_at
#print axioms jointMove
#print axioms joint_clocks
#print axioms oneMove_of_at
#print axioms move_two_at
#print axioms double_at
#print axioms headDouble
#print axioms columnWalk_joint
#print axioms walk_joint

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_jointmove

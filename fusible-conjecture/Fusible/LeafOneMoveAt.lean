-- `LeafOneMoveAt` proves `Leaf_jointmove.OneMoveAt` from `OneLimitCell` for any walk start.
module

public import Fusible.LeafJointMove
public import Fusible.LeafOneMove
public import Fusible.LeafSucc

@[expose] public section

/-! `OneMoveAt` is `CWDouble.OneMove` with the walk start R free. It has two cases by the
moving stage:

* a **successor** (`0 < jx`): `Leaf_onemove.succ_mid` already holds for every start R, and its
  input `CWSingle.SuccStage` is proved outright (`Leaf_limitmove.succStage`). Closed here.
* a **limit** (`jx = 0`, "One limit change"). The argument never reads
  the start: the move continues from the cell being visited. As `Leaf_jointmove` does for
  `State`, a `Mid` state is restarted at its own cell (`hereM`), and the state reached from there
  is read back from R with the earlier trace in front (`backM`, `Leaf_jointmove.visit_rebase`).
  So the limit case is needed only from the current cell: the named input `OneLimitCell`.
  `oneLimitCell_of` proves the converse, so `OneLimitCell` asks nothing beyond `OneMoveAt`.

Nothing is restated: `Mid`, `Cond`, `OneMove` from CWDouble; `OneMoveAt`, `JointLanding`,
`visit_*` from Leaf_jointmove; `succ_mid`, `OneLimit` from Leaf_onemove; `succStage`,
`LimitMoveCell` from Leaf_limitmove. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
open ColumnWalkCore (Visit roof refAt k0)
open CWDouble (Mid Cond)
noncomputable section

/-! ## Restarting a `Mid` state at its own cell -/

section Rebase
variable {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ}

/-- The visited point of a `Mid` state (the `Y` of its visit). -/
def mY (m : Mid P v x y gx gy c R) : ℚ := (m.cA.core + m.N) / 2

/-- The same `Mid` state with another start, elapsed time and visit (roofs, cores, projection
and K kept). -/
def reMid (m : Mid P v x y gx gy c R) (R' : ℚ) (d0' : ℤ) (w : Visit v R' (mY m) m.K d0') :
    Mid P v x y gx gy c R' :=
  ⟨m.A, m.B, m.flip, m.sides, m.cA, m.cB, m.order, m.s, m.N, m.proj, m.K, d0', w⟩

theorem reMid_mx (m : Mid P v x y gx gy c R) (R' : ℚ) (d0' : ℤ) (w : Visit v R' (mY m) m.K d0') :
    (reMid m R' d0' w).mx = m.mx := rfl
theorem reMid_my (m : Mid P v x y gx gy c R) (R' : ℚ) (d0' : ℤ) (w : Visit v R' (mY m) m.K d0') :
    (reMid m R' d0' w).my = m.my := rfl
theorem reMid_jx (m : Mid P v x y gx gy c R) (R' : ℚ) (d0' : ℤ) (w : Visit v R' (mY m) m.K d0') :
    (reMid m R' d0' w).jx = m.jx := rfl
theorem reMid_τ (m : Mid P v x y gx gy c R) (R' : ℚ) (d0' : ℤ) (w : Visit v R' (mY m) m.K d0') :
    (reMid m R' d0' w).τ = m.τ - m.d0 + d0' := by
  show d0' + (m.K : ℤ) - c - m.cA.j - m.cB.j = (m.d0 + m.K - c - m.cA.j - m.cB.j) - m.d0 + d0'
  ring

/-- The state restarted at its own cell, at time 0. -/
def hereM (m : Mid P v x y gx gy c R) {kk : ℕ} (hK : m.K = hmax (mY m) + 1 + kk) :
    Mid P v x y gx gy c (cellR (mY m) kk) :=
  reMid m _ 0 (by rw [hK]; exact Leaf_jointmove.visit_self v (mY m) kk)

/-- A state reached from the current cell of `m`, read again from the start of `m`. -/
def backM (m : Mid P v x y gx gy c R) {kk : ℕ} (hK : m.K = hmax (mY m) + 1 + kk)
    {gx' gy' c' : ℕ} (m' : Mid P v x y gx' gy' c' (cellR (mY m) kk)) (re : m'.Real) :
    Mid P v x y gx' gy' c' R :=
  reMid m' R (m.d0 + m'.d0) (Leaf_jointmove.visit_rebase m.visit hK m'.visit re)

theorem hereM_τ (m : Mid P v x y gx gy c R) {kk : ℕ} (hK : m.K = hmax (mY m) + 1 + kk) :
    (hereM m hK).τ = m.τ - m.d0 := by
  unfold hereM; rw [reMid_τ]; ring

theorem backM_τ (m : Mid P v x y gx gy c R) {kk : ℕ} (hK : m.K = hmax (mY m) + 1 + kk)
    {gx' gy' c' : ℕ} (m' : Mid P v x y gx' gy' c' (cellR (mY m) kk)) (re : m'.Real) :
    (backM m hK m' re).τ = m'.τ + m.d0 := by
  unfold backM; rw [reMid_τ]; ring

theorem backM_real (m : Mid P v x y gx gy c R) (r0 : m.Real) {kk : ℕ}
    (hK : m.K = hmax (mY m) + 1 + kk) {gx' gy' c' : ℕ}
    (m' : Mid P v x y gx' gy' c' (cellR (mY m) kk)) (re : m'.Real) : (backM m hK m' re).Real :=
  show 0 ≤ m.d0 + m'.d0 from add_nonneg r0 re

end Rebase

/-! ## The limit case from the current cell: the named input -/

/-- **Double step, one side, limit stage, seen from the current cell ("One limit
change", as used; rules 1–2).** `Leaf_onemove.OneLimit` for a
`Mid` state whose walk starts at its own visited cell `cellR Y kk`, with `K = h(Y)+1+kk` and
d₀ = 0. Under `jx = 0`, `Cond` is rule 1, the margin −1 on the other side's eligible limit core,
or rule 2 on an eligible core. -/
def OneLimitCell : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {Y : ℚ} {kk : ℕ} (m : Mid P v x y k gy (k+1) (cellR Y kk)), mY m = Y →
    m.K = hmax Y + 1 + kk → m.d0 = 0 → m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∃ m' : Mid P v x y (k+1) gy (k+1) (cellR Y kk),
    m'.Real ∧ m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ

/-! ## Main theorem -/

/-- **`Leaf_jointmove.OneMoveAt`,
PROVED UNDER `OneLimitCell`.** The successor case is `Leaf_onemove.succ_mid` with the compiled
`Leaf_limitmove.succStage`; the limit case is `OneLimitCell` at the current cell, read back from
the start R. -/
theorem oneMoveAt (lim : OneLimitCell) : Leaf_jointmove.OneMoveAt := by
  intro P v X V r n D l H k data k0k kD x y arms dx gy hgy R m re cond
  rcases Nat.eq_zero_or_pos m.jx with h0 | hpos
  · obtain ⟨kk, hK⟩ : ∃ kk : ℕ, m.K = hmax (mY m) + 1 + kk :=
      Leaf_jointmove.visit_index m.visit
    obtain ⟨m1, r1, hx, hy, ht⟩ :=
      lim data k0k kD arms dx hgy (hereM m hK) rfl hK rfl h0 cond
    refine ⟨backM m hK m1 r1, backM_real m re hK m1 r1, hx, hy, ?_⟩
    rw [backM_τ]; rw [hereM_τ] at ht; linarith
  · exact Leaf_onemove.succ_mid Leaf_limitmove.succStage data k0k
      (lt_of_lt_of_le kD data.start) arms dx m re hpos

/-- The converse: `OneLimitCell` is `OneMoveAt` at the start `cellR Y kk`, so it asks no more
than the any-start move. -/
theorem oneLimitCell_of (one : Leaf_jointmove.OneMoveAt) : OneLimitCell := by
  intro P v X V r n D l H k data k0k kD x y arms dx gy hgy Y kk m _ _ d0 _ cond
  exact one data k0k kD arms dx hgy m (show 0 ≤ m.d0 by rw [d0]) cond

/-- The sibling leaf `Leaf_onemove.OneLimit` (R = R_{k+1}) follows. -/
theorem oneLimit (lim : OneLimitCell) : Leaf_onemove.OneLimit := by
  intro P v X V r n D l H k data k0k kD x y arms dx gy hgy R _ m re _ cond
  exact oneMoveAt lim data k0k kD arms dx hgy m re cond

/-- `CWDouble.OneMove` (R = R_{k+1}), PROVED UNDER `OneLimitCell`. -/
theorem oneMove (lim : OneLimitCell) : CWDouble.OneMove :=
  Leaf_jointmove.oneMove_of_at (oneMoveAt lim)

/-! ## Plugged into its consumers -/

/-- `CWCarryTop.HeadDouble` (at the head), PROVED UNDER `OneLimitCell` and
`JointLanding`. -/
theorem headDouble (lim : OneLimitCell) (land : Leaf_jointmove.JointLanding) :
    CWCarryTop.HeadDouble :=
  Leaf_jointmove.headDouble (oneMoveAt lim) (Leaf_jointmove.jointMoveAt land)

/-- **Walk** on the start-free leaves: `InitialWalk`, `LimitMoveCell`,
`OneLimitCell`, `JointLanding`, `HeadAtL` (SuccStage, LimitMove, HeadLimit, OneMove, JointMove
and HeadDouble discharged). -/
theorem walk_leaves4 (iw : CWStart.InitialWalk) (cell : Leaf_limitmove.LimitMoveCell)
    (lim : OneLimitCell) (land : Leaf_jointmove.JointLanding) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  Leaf_limitmove.walk_leaves3 iw cell (oneMove lim) (Leaf_jointmove.jointMove land)
    (headDouble lim land) atL

/-- The same, for the column walk. -/
theorem columnWalk_leaves4 (iw : CWStart.InitialWalk) (cell : Leaf_limitmove.LimitMoveCell)
    (lim : OneLimitCell) (land : Leaf_jointmove.JointLanding) (atL : ColumnWalk2.HeadAtL) :
    WalkAdapter.ColumnWalk :=
  Leaf_limitmove.columnWalk_leaves3 iw cell (oneMove lim) (Leaf_jointmove.jointMove land)
    (headDouble lim land) atL

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.reMid_τ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.hereM_τ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.backM_τ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.backM_real
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.oneMoveAt
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.oneLimitCell_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.oneLimit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.oneMove
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.headDouble
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.walk_leaves4
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat.columnWalk_leaves4

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_onemoveat

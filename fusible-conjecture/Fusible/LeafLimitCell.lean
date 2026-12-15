-- `LeafLimitCell`: the leaves `Leaf_limitmove.LimitMoveCell` and
-- `Leaf_onemove.OneLimit` from one limit move.
module

public import Fusible.LeafSucc
public import Fusible.LeafOneMove

@[expose] public section

/-! "OneLimit and LimitMove are the same step ". The two leaves
differ only in bookkeeping: `LimitMoveCell` is stated on `ColumnWalkCore.State` (column k, the
increment taken after the move), `OneLimit` on `CWDouble.Mid` (column k+1, the increment charged
up front). Both follow here from one input, `LimitCell`: the single limit move on `Mid` from the
visited cell, with the gains states ("before increment both margins gain at least
one, a moving exception is restored, and τ gains at least two by the additional elapsed step").

* `limitAt`: the move from the visited cell gives it from any real start (trace prepended,
  `CellTrace.append`), exactly as `Leaf_limitmove.limitMoveAt`.
* `oneLimit : OneLimit` (τ gains two, one is asked).
* `limitMoveCell : LimitMoveCell`: through `CWDouble.toMid`, the move, the unchanged roof y
  rebuilt on grid k+1, and `CWDouble.ofMid`; level one needs the restored moving exception.

Nothing of ColumnWalkCore, CWDouble, CWSingle, ColumnWalk2 or the two leaf modules is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitcell
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open CWDouble (Mid Cond Lv toMid ofMid)
noncomputable section

/-! ## The one input -/

/-- **One limit change from the visited cell.** Arm x's roof drops one tick between
columns k and k+1, its side is a limit (`jx = 0`), arm y's roof sits on grid `gy`; the state is
read at column k+1 (`Mid`, increment charged) and starts at its own visited cell
`cellR Y kk`, `K = h(Y)+1+kk`, at time 0. When the move is funded (`Cond`), the new ceiling core
of x (the translate on `α − b_{m_A}`), the fixed lag or the resets
 give a real visit with x's roof on grid k+1 in which both margins gain at least one,
the moving side is back at level one or on an eligible core ("a moving exception is restored"),
and τ gains at least two. -/
def LimitCell : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  (∃ kk : ℕ, R = cellR ((m.cA.core + m.N) / 2) kk ∧
    m.K = hmax ((m.cA.core + m.N) / 2) + 1 + kk) →
  m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∃ m' : Mid P v x y (k+1) gy (k+1) R, m'.Real ∧
    m.mx + 1 ≤ m'.mx ∧ (1 ≤ m'.mx ∨ S3Core.Eligible m'.ex) ∧ m.my + 1 ≤ m'.my ∧
    m.τ + 2 ≤ m'.τ

/-! ## Any real start -/

/-- **The start is not read:** `LimitCell` at any real start. -/
theorem limitAt (cell : LimitCell) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) {gy : ℕ} (hgy : gy = k ∨ gy = k+1) {R : ℚ}
    (m : Mid P v x y k gy (k+1) R) (re : m.Real) (j0 : m.jx = 0)
    (cond : Cond m.jx m.jy m.mx m.my m.ex m.ey) :
    ∃ m' : Mid P v x y (k+1) gy (k+1) R, m'.Real ∧
      m.mx + 1 ≤ m'.mx ∧ (1 ≤ m'.mx ∨ S3Core.Eligible m'.ex) ∧ m.my + 1 ≤ m'.my ∧
      m.τ + 2 ≤ m'.τ := by
  obtain ⟨d, kk, t, hK, hd⟩ := m.visit.real re
  let m0 : Mid P v x y k gy (k+1) (cellR ((m.cA.core + m.N) / 2) kk) :=
    { m with
      d0 := 0
      visit := ⟨cellR ((m.cA.core + m.N) / 2) kk, 0, 0, 0, kk, .nil _, .nil _, hK, by simp,
        Or.inl rfl⟩ }
  obtain ⟨m1, re1, gx, rx, gy', g1⟩ := cell data hk kl arms dx hgy m0 rfl ⟨kk, rfl, hK⟩ j0 cond
  obtain ⟨d', kk', t', hK', hd'⟩ := m1.visit.real re1
  let m' : Mid P v x y (k+1) gy (k+1) R :=
    { m1 with
      d0 := ((d + d' : ℕ) : ℤ)
      visit := ⟨R, 0, d + d', 0, kk', .nil _, t.append t', hK', by simp, Or.inl rfl⟩ }
  refine ⟨m', ?_, gx, rx, gy', ?_⟩
  · show (0 : ℤ) ≤ ((d + d' : ℕ) : ℤ)
    positivity
  · have e0 : m0.τ = m.τ - d := by
      show (0 : ℤ) + m.K - ((k+1 : ℕ) : ℤ) - m.cA.j - m.cB.j =
        m.d0 + m.K - ((k+1 : ℕ) : ℤ) - m.cA.j - m.cB.j - d
      rw [hd]; ring
    have e1 : m'.τ = m1.τ + d := by
      show ((d + d' : ℕ) : ℤ) + m1.K - ((k+1 : ℕ) : ℤ) - m1.cA.j - m1.cB.j =
        m1.d0 + m1.K - ((k+1 : ℕ) : ℤ) - m1.cA.j - m1.cB.j + d
      rw [hd']; push_cast; ring
    have : m0.τ + 2 ≤ m1.τ := g1
    rw [e1]
    linarith

/-! ## OneLimit -/

/-- **`Leaf_onemove.OneLimit`, from `LimitCell`.** -/
theorem oneLimit (cell : LimitCell) : Leaf_onemove.OneLimit := by
  intro P v X V r n D l H k data hk kD x y arms dx gy hgy R _ m re j0 cond
  obtain ⟨m', re', a, -, b, t⟩ :=
    limitAt cell data hk (lt_of_lt_of_le kD data.start) arms dx hgy m re j0 cond
  exact ⟨m', re', a, b, by linarith⟩

/-- `CWDouble.OneMove`, from `LimitCell` and the proved successor stage. -/
theorem oneMove (cell : LimitCell) : CWDouble.OneMove :=
  Leaf_onemove.oneMove_proved Leaf_limitmove.succStage (oneLimit cell)

/-! ## LimitMoveCell -/

/-- Level two in post-increment units on a column-(k+1) `Mid` is level one of the state. -/
theorem level_ofMid {P v X V : ℚ} {H k : ℕ} {R : ℚ}
    (m : Mid P v (V - bit H) (X + bit H) (k+1) (k+1) (k+1) R)
    (h : Lv 2 m.mx m.my m.ex m.ey) : (ofMid m).Level 1 := by
  unfold ColumnWalkCore.State.Level
  have eA : (ofMid m).A0 = m.A0 := rfl
  have eB : (ofMid m).B0 = m.B0 := rfl
  rw [eA, eB]
  cases hf : m.flip
  · obtain ⟨h1, h2, -, -, h5, h6⟩ := Mid.arms_false m hf
    rw [h1, h2, h5, h6] at h
    rcases h with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)
  · obtain ⟨h1, h2, -, -, h5, h6⟩ := Mid.arms_true m hf
    rw [h1, h2, h5, h6] at h
    rcases h with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)

/-- The move from a column-k state read at k+1 (arm y's roof unchanged): level one before
(`Lv 1`), level two after, τ two larger. -/
theorem step (cell : LimitCell) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) (dy : roof y (k+1) = roof y k) {R : ℚ}
    (m : Mid P v x y k k (k+1) R) (re : m.Real) (j0 : m.jx = 0)
    (lv : Lv 1 m.mx m.my m.ex m.ey) :
    ∃ m2 : Mid P v x y (k+1) (k+1) (k+1) R, m2.Real ∧ Lv 2 m2.mx m2.my m2.ex m2.ey ∧
      m.τ + 2 ≤ m2.τ := by
  have cond : Cond m.jx m.jy m.mx m.my m.ex m.ey := by
    rcases lv with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inr (Or.inl ⟨j0, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨j0, by omega, c, by omega⟩))
    · exact Or.inr (Or.inl ⟨j0, by omega, by omega⟩)
  obtain ⟨m1, re1, gx, rx, gy, gt⟩ := limitAt cell data hk kl arms dx (Or.inl rfl) m re j0 cond
  obtain ⟨-, ey⟩ := CWDouble.y_stable m m1
  let m2 : Mid P v x y (k+1) (k+1) (k+1) R :=
    { m1 with
      sides := by
        rcases m1.sides with ⟨hf, h1, h2⟩ | ⟨hf, h1, h2⟩
        · exact Or.inl ⟨hf, h1, h2.trans dy.symm⟩
        · exact Or.inr ⟨hf, h1.trans dy.symm, h2⟩ }
  refine ⟨m2, re1, ?_, gt⟩
  show Lv 2 m1.mx m1.my m1.ex m1.ey
  rcases lv with ⟨a, b⟩ | ⟨a, b, -⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · rcases rx with r1 | r1
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, r1⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by rw [ey]; exact c⟩)

/-- **`Leaf_limitmove.LimitMoveCell`, from `LimitCell`.** -/
theorem limitMoveCell (cell : LimitCell) : Leaf_limitmove.LimitMoveCell := by
  intro P v X V r n D l H k data hk kl x y xy hx hy lim R st hd _ lv
  have re : st.Real := show (0 : ℤ) ≤ st.d0 by rw [hd]
  have lv0 := CWDouble.toMid_level st lv
  have t0 := CWDouble.toMid_τ st
  rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- arm x = V − u is `toMid`'s first arm
    have j0 : (toMid st).jx = 0 := by
      by_cases h : st.A = roof (V - bit H) k ∧ st.B = roof (X + bit H) k
      · obtain ⟨-, -, h3, -⟩ := Mid.arms_false (toMid st) (if_pos h)
        rw [h3]; exact lim st.cA h.1
      · obtain ⟨-, -, h3, -⟩ := Mid.arms_true (toMid st) (if_neg h)
        rw [h3]; exact lim st.cB (st.sides.resolve_left h).2
    obtain ⟨m2, re2, lv2, t2⟩ :=
      step cell data hk kl (Or.inl ⟨rfl, rfl⟩) hx hy (toMid st) re j0 lv0
    refine ⟨ofMid m2, re2, level_ofMid m2 lv2, ?_⟩
    rw [CWDouble.ofMid_τ]; omega
  · -- arm x = X + u: `toMid` with the arms named in the other order
    have j0 : (toMid st).swap.jx = 0 := by
      rw [Mid.swap_jx]
      by_cases h : st.A = roof (V - bit H) k ∧ st.B = roof (X + bit H) k
      · obtain ⟨-, -, -, h4, -⟩ := Mid.arms_false (toMid st) (if_pos h)
        rw [h4]; exact lim st.cB h.2
      · obtain ⟨-, -, -, h4, -⟩ := Mid.arms_true (toMid st) (if_neg h)
        rw [h4]; exact lim st.cA (st.sides.resolve_left h).1
    have lv1 : Lv 1 (toMid st).swap.mx (toMid st).swap.my (toMid st).swap.ex
        (toMid st).swap.ey := by
      rw [Mid.swap_mx, Mid.swap_my, Mid.swap_ex, Mid.swap_ey]
      exact CWDouble.lv_swap lv0
    obtain ⟨m2, re2, lv2, t2⟩ :=
      step cell data hk kl (Or.inr ⟨rfl, rfl⟩) hx hy (toMid st).swap
        ((Mid.swap_real _).mpr re) j0 lv1
    have lv3 : Lv 2 m2.swap.mx m2.swap.my m2.swap.ex m2.swap.ey := by
      rw [Mid.swap_mx, Mid.swap_my, Mid.swap_ex, Mid.swap_ey]
      exact CWDouble.lv_swap lv2
    refine ⟨ofMid m2.swap, (Mid.swap_real _).mpr re2, level_ofMid m2.swap lv3, ?_⟩
    rw [CWDouble.ofMid_τ, Mid.swap_τ]
    rw [Mid.swap_τ] at t2
    omega

/-! ## The limit side and the walk -/

/-- `CWSingle.LimitMove` (start `refAt (k+1)`), from `LimitCell`. -/
theorem limitMove (cell : LimitCell) : CWSingle.LimitMove :=
  Leaf_limitmove.limitMove (limitMoveCell cell)

/-- `ColumnWalk2.HeadLimit` (start `cellR v q`), from `LimitCell`. -/
theorem headLimit (cell : LimitCell) : ColumnWalk2.HeadLimit :=
  Leaf_limitmove.headLimit (limitMoveCell cell)

/-- **Walk** with SuccStage proved and LimitMove, HeadLimit and OneMove
all from `LimitCell` (`Leaf_limitmove.walk_leaves3`). -/
theorem walk_leaves4 (iw : CWStart.InitialWalk) (cell : LimitCell)
    (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  Leaf_limitmove.walk_leaves3 iw (limitMoveCell cell) (oneMove cell) joint hd atL

theorem columnWalk_leaves4 (iw : CWStart.InitialWalk) (cell : LimitCell)
    (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    WalkAdapter.ColumnWalk :=
  Leaf_limitmove.columnWalk_leaves3 iw (limitMoveCell cell) (oneMove cell) joint hd atL

#print axioms limitAt
#print axioms oneLimit
#print axioms oneMove
#print axioms level_ofMid
#print axioms step
#print axioms limitMoveCell
#print axioms limitMove
#print axioms headLimit
#print axioms walk_leaves4
#print axioms columnWalk_leaves4

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitcell

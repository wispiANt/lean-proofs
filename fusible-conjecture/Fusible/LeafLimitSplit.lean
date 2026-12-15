-- `LeafLimitSplit`: applied to `Leaf_limitcell.LimitCell`.
-- LimitCell's conclusion is split: both margins +1 and τ+1 always; τ+2 and the restored moving
-- exception only when the other margin is at least −1 (post-increment units). Every consumer of
-- LimitCell is rebuilt from the split form, and Cond's third case is proved on its
-- own, with τ+1 only.
module

public import Fusible.LeafLimitCell

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitsplit
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open CWDouble (Mid Cond Lv toMid ofMid)
open Leaf_onemove (clx xcore)
noncomputable section

/-! ## The split statement -/

/-- **One limit change, split.** The setting of
`Leaf_limitcell.LimitCell`. Always: a real visit with x's roof on grid k+1, both margins at least
one larger, τ at least one larger. When the other margin is at least −1 here (at least zero
before the increment, the setting): also the moving exception restored and τ at
least two larger. -/
def LimitCellSplit : Prop :=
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
    m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ ∧
    (-1 ≤ m.my → (1 ≤ m'.mx ∨ S3Core.Eligible m'.ex) ∧ m.τ + 2 ≤ m'.τ)

/-- **Named input: the non-exceptional limit change.** `LimitCell` with the other
margin at least −1. This is the content `LeafLimitCell2` proves
(`main_of_cell` takes its `LimitCell` here). -/
def LimitCellMain : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  (∃ kk : ℕ, R = cellR ((m.cA.core + m.N) / 2) kk ∧
    m.K = hmax ((m.cA.core + m.N) / 2) + 1 + kk) →
  m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey → -1 ≤ m.my →
  ∃ m' : Mid P v x y (k+1) gy (k+1) R, m'.Real ∧
    m.mx + 1 ≤ m'.mx ∧ (1 ≤ m'.mx ∨ S3Core.Eligible m'.ex) ∧ m.my + 1 ≤ m'.my ∧
    m.τ + 2 ≤ m'.τ

/-- **The weaker exceptional case (Cond's third case).** The other
margin is below −1 here (−1 before the increment, on an eligible limit core, `exc_case`).
Asked: both margins at least one larger and τ at least one larger. -/
def LimitCellExc : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  (∃ kk : ℕ, R = cellR ((m.cA.core + m.N) / 2) kk ∧
    m.K = hmax ((m.cA.core + m.N) / 2) + 1 + kk) →
  m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey → m.my < -1 →
  ∃ m' : Mid P v x y (k+1) gy (k+1) R, m'.Real ∧
    m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ

/-- With a limit side, the other margin below −1 is exactly `Cond`'s third case: moving margin
at least zero, other margin −2, the other side a limit on an eligible core. -/
theorem exc_case {jx jy : ℕ} {mx my : ℤ} {ex ey : ℚ} (j0 : jx = 0)
    (c : Cond jx jy mx my ex ey) (h : my < -1) :
    0 ≤ mx ∧ my = -2 ∧ jy = 0 ∧ S3Core.Eligible ey := by
  rcases c with h1 | ⟨-, -, h2⟩ | ⟨-, a, b, c, d⟩ | ⟨-, -, -, h4⟩
  · omega
  · omega
  · exact ⟨a, by omega, c, d⟩
  · omega

/-- The old `LimitCell` gives the non-exceptional input (`LeafLimitCell2` plugs in here). -/
theorem main_of_cell (cell : Leaf_limitcell.LimitCell) : LimitCellMain := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 st j0 cond _
  exact cell data hk kl arms dx hgy m d0 st j0 cond

/-- **`LimitCellSplit` from the two cases.** -/
theorem split_of (main : LimitCellMain) (exc : LimitCellExc) : LimitCellSplit := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 st j0 cond
  by_cases h : -1 ≤ m.my
  · obtain ⟨m', re, a, b, c, t⟩ := main data hk kl arms dx hgy m d0 st j0 cond h
    exact ⟨m', re, a, c, by omega, fun _ => ⟨b, t⟩⟩
  · obtain ⟨m', re, a, c, t⟩ := exc data hk kl arms dx hgy m d0 st j0 cond (by omega)
    exact ⟨m', re, a, c, t, fun h' => absurd h' h⟩

/-- The split form is weaker than the old `LimitCell`. -/
theorem split_of_cell (cell : Leaf_limitcell.LimitCell) : LimitCellSplit := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 st j0 cond
  obtain ⟨m', re, a, b, c, t⟩ := cell data hk kl arms dx hgy m d0 st j0 cond
  exact ⟨m', re, a, c, by omega, fun _ => ⟨b, t⟩⟩

/-! ## Any real start -/

/-- `LimitCellSplit` at any real start (trace prepended), as `Leaf_limitcell.limitAt`. -/
theorem limitAt (split : LimitCellSplit) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) {gy : ℕ} (hgy : gy = k ∨ gy = k+1) {R : ℚ}
    (m : Mid P v x y k gy (k+1) R) (re : m.Real) (j0 : m.jx = 0)
    (cond : Cond m.jx m.jy m.mx m.my m.ex m.ey) :
    ∃ m' : Mid P v x y (k+1) gy (k+1) R, m'.Real ∧
      m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ ∧
      (-1 ≤ m.my → (1 ≤ m'.mx ∨ S3Core.Eligible m'.ex) ∧ m.τ + 2 ≤ m'.τ) := by
  obtain ⟨d, kk, t, hK, hd⟩ := m.visit.real re
  let m0 : Mid P v x y k gy (k+1) (cellR ((m.cA.core + m.N) / 2) kk) :=
    { m with
      d0 := 0
      visit := ⟨cellR ((m.cA.core + m.N) / 2) kk, 0, 0, 0, kk, .nil _, .nil _, hK, by simp,
        Or.inl rfl⟩ }
  obtain ⟨m1, re1, gx, gy', g1, more⟩ := split data hk kl arms dx hgy m0 rfl ⟨kk, rfl, hK⟩ j0 cond
  obtain ⟨d', kk', t', hK', hd'⟩ := m1.visit.real re1
  let m' : Mid P v x y (k+1) gy (k+1) R :=
    { m1 with
      d0 := ((d + d' : ℕ) : ℤ)
      visit := ⟨R, 0, d + d', 0, kk', .nil _, t.append t', hK', by simp, Or.inl rfl⟩ }
  have e0 : m0.τ = m.τ - d := by
    show (0 : ℤ) + m.K - ((k+1 : ℕ) : ℤ) - m.cA.j - m.cB.j =
      m.d0 + m.K - ((k+1 : ℕ) : ℤ) - m.cA.j - m.cB.j - d
    rw [hd]; ring
  have e1 : m'.τ = m1.τ + d := by
    show ((d + d' : ℕ) : ℤ) + m1.K - ((k+1 : ℕ) : ℤ) - m1.cA.j - m1.cB.j =
      m1.d0 + m1.K - ((k+1 : ℕ) : ℤ) - m1.cA.j - m1.cB.j + d
    rw [hd']; push_cast; ring
  refine ⟨m', ?_, gx, gy', ?_, ?_⟩
  · show (0 : ℤ) ≤ ((d + d' : ℕ) : ℤ)
    positivity
  · have : m0.τ + 1 ≤ m1.τ := g1
    rw [e1]; linarith
  · intro h
    obtain ⟨r, g2⟩ := more h
    refine ⟨r, ?_⟩
    have : m0.τ + 2 ≤ m1.τ := g2
    rw [e1]; linarith

/-! ## OneLimit and OneMove -/

/-- **`Leaf_onemove.OneLimit`, from `LimitCellSplit`** (τ+1 is all it asks, in every case of
`Cond`, the third included). -/
theorem oneLimit (split : LimitCellSplit) : Leaf_onemove.OneLimit := by
  intro P v X V r n D l H k data hk kD x y arms dx gy hgy R _ m re j0 cond
  obtain ⟨m', re', a, b, c, -⟩ :=
    limitAt split data hk (lt_of_lt_of_le kD data.start) arms dx hgy m re j0 cond
  exact ⟨m', re', a, b, c⟩

/-- `CWDouble.OneMove` (which consumes only +1), from `LimitCellSplit` and the proved successor
stage. -/
theorem oneMove (split : LimitCellSplit) : CWDouble.OneMove :=
  Leaf_onemove.oneMove_proved Leaf_limitmove.succStage (oneLimit split)

/-! ## LimitMoveCell -/

/-- The move from a column-k state read at k+1: level one before (`Lv 1`, so the other margin
is at least −1 by `lv_low` and the strong branch applies), level two after, τ two larger. -/
theorem step (split : LimitCellSplit) {P v X V r : ℚ} {n D l H k : ℕ}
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
  have my1 : -1 ≤ m.my := by
    have := (CWDouble.lv_low lv).2
    omega
  obtain ⟨m1, re1, gx, gy, -, more⟩ := limitAt split data hk kl arms dx (Or.inl rfl) m re j0 cond
  obtain ⟨rx, gt⟩ := more my1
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

/-- **`Leaf_limitmove.LimitMoveCell`, from `LimitCellSplit`.** -/
theorem limitMoveCell (split : LimitCellSplit) : Leaf_limitmove.LimitMoveCell := by
  intro P v X V r n D l H k data hk kl x y xy hx hy lim R st hd _ lv
  have re : st.Real := show (0 : ℤ) ≤ st.d0 by rw [hd]
  have lv0 := CWDouble.toMid_level st lv
  have t0 := CWDouble.toMid_τ st
  rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have j0 : (toMid st).jx = 0 := by
      by_cases h : st.A = roof (V - bit H) k ∧ st.B = roof (X + bit H) k
      · obtain ⟨-, -, h3, -⟩ := Mid.arms_false (toMid st) (if_pos h)
        rw [h3]; exact lim st.cA h.1
      · obtain ⟨-, -, h3, -⟩ := Mid.arms_true (toMid st) (if_neg h)
        rw [h3]; exact lim st.cB (st.sides.resolve_left h).2
    obtain ⟨m2, re2, lv2, t2⟩ :=
      step split data hk kl (Or.inl ⟨rfl, rfl⟩) hx hy (toMid st) re j0 lv0
    refine ⟨ofMid m2, re2, Leaf_limitcell.level_ofMid m2 lv2, ?_⟩
    rw [CWDouble.ofMid_τ]; omega
  · have j0 : (toMid st).swap.jx = 0 := by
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
      step split data hk kl (Or.inr ⟨rfl, rfl⟩) hx hy (toMid st).swap
        ((Mid.swap_real _).mpr re) j0 lv1
    have lv3 : Lv 2 m2.swap.mx m2.swap.my m2.swap.ex m2.swap.ey := by
      rw [Mid.swap_mx, Mid.swap_my, Mid.swap_ex, Mid.swap_ey]
      exact CWDouble.lv_swap lv2
    refine ⟨ofMid m2.swap, (Mid.swap_real _).mpr re2, Leaf_limitcell.level_ofMid m2.swap lv3, ?_⟩
    rw [CWDouble.ofMid_τ, Mid.swap_τ]
    rw [Mid.swap_τ] at t2
    omega

/-- `CWSingle.LimitMove`, from `LimitCellSplit`. -/
theorem limitMove (split : LimitCellSplit) : CWSingle.LimitMove :=
  Leaf_limitmove.limitMove (limitMoveCell split)

/-- `ColumnWalk2.HeadLimit`, from `LimitCellSplit`. -/
theorem headLimit (split : LimitCellSplit) : ColumnWalk2.HeadLimit :=
  Leaf_limitmove.headLimit (limitMoveCell split)

/-- **Walk** with LimitMove, HeadLimit and OneMove all from
`LimitCellSplit`. -/
theorem walk_split (iw : CWStart.InitialWalk) (split : LimitCellSplit)
    (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  Leaf_limitmove.walk_leaves3 iw (limitMoveCell split) (oneMove split) joint hd atL

theorem columnWalk_split (iw : CWStart.InitialWalk) (split : LimitCellSplit)
    (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    WalkAdapter.ColumnWalk :=
  Leaf_limitmove.columnWalk_leaves3 iw (limitMoveCell split) (oneMove split) joint hd atL

/-! ## The exceptional case on its own -/

section Exc
variable {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ}

/-- Arm x's margin: the lag counts against it only when x is the smaller side. -/
theorem mx_eq (m : Mid P v x y gx gy c R) :
    m.mx = (m.K : ℤ) - (bif m.flip then (m.s : ℤ) else 0) - (clx m : ℤ) - m.jy := by
  unfold Mid.mx Mid.jy clx Mid.A0 Mid.B0
  cases m.flip <;> simp only [cond_true, cond_false] <;> ring

/-- Arm y's margin, with y's clock read as `clx m.swap`. -/
theorem my_eq (m : Mid P v x y gx gy c R) :
    m.my = (m.K : ℤ) - (bif m.flip then 0 else (m.s : ℤ)) - (clx m.swap : ℤ) - m.jx := by
  have hc : clx m.swap =
      bif m.flip then S3Core.clock c m.cA.p m.cA.i else S3Core.clock c m.cB.p m.cB.i := by
    show (bif (!m.flip) then S3Core.clock c m.cB.p m.cB.i else S3Core.clock c m.cA.p m.cA.i) = _
    cases m.flip <;> rfl
  rw [hc]
  unfold Mid.my Mid.jx Mid.A0 Mid.B0
  cases m.flip <;> simp only [cond_true, cond_false] <;> ring

theorem τ_eq (m : Mid P v x y gx gy c R) :
    m.τ = m.d0 + (m.K : ℤ) - (c : ℤ) - m.jx - m.jy := by
  unfold Mid.τ Mid.jx Mid.jy
  cases m.flip <;> simp only [cond_true, cond_false] <;> ring

/-- Arm y's clock is fixed by its roof. -/
theorem yclock_kept {gx' : ℕ} {R' : ℚ} (m : Mid P v x y gx gy c R)
    (m' : Mid P v x y gx' gy c R') : clx m'.swap = clx m.swap := by
  obtain ⟨A, cy, hA, -, -, hc⟩ := xcore m.swap
  obtain ⟨A', cy', hA', -, -, hc'⟩ := xcore m'.swap
  obtain ⟨hp, -, hi, -, -⟩ := CWSingle.cc_eq cy cy' (hA.trans hA'.symm)
  rw [← hc, ← hc', hp, hi]

/-- The same frame with another visit (precision K, time d₀). -/
def revisit {gx' : ℕ} {R1 : ℚ} (m1 : Mid P v x y gx' gy c R1) {R' : ℚ} {K : ℕ} {d0 : ℤ}
    (w : Visit v R' ((m1.cA.core + m1.N) / 2) K d0) : Mid P v x y gx' gy c R' :=
  { m1 with K := K, d0 := d0, visit := w }

/-- The real visit given by a trace from the walk start R. -/
theorem visitOf {R Y' : ℚ} {d kk' : ℕ} (t : CellTrace 2 R d (cellR Y' kk')) :
    Visit v R Y' (hmax Y' + 1 + kk') (d : ℤ) :=
  ⟨R, 0, d, 0, kk', .nil _, t, rfl, by simp, Or.inl rfl⟩

/-- **The fixed-lag count with no elapsed step.** Lag and order kept (or lag zero), both
clocks kept, arm y's run kept, new precision at least `K+1+I`: both margins gain
one and τ gains one, whatever the other margin is. -/
theorem exc_pays {gx' : ℕ} {R' : ℚ} (m : Mid P v x y gx gy c R)
    (m' : Mid P v x y gx' gy c R') (hs : m'.s = m.s) (hfl : m'.flip = m.flip ∨ m.s = 0)
    (hcx : clx m' = clx m) (hcy : clx m'.swap = clx m.swap) (hjy : m'.jy = m.jy)
    (j0 : m.jx = 0) (d0 : m.d0 = 0) (hK : m.K + 1 + m'.jx ≤ m'.K) (hd : 0 ≤ m'.d0) :
    m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ := by
  have bx : (bif m'.flip then (m'.s : ℤ) else 0) = (bif m.flip then (m.s : ℤ) else 0) := by
    rcases hfl with h | h
    · rw [h, hs]
    · rw [hs, h]; cases m.flip <;> cases m'.flip <;> rfl
  have bY : (bif m'.flip then 0 else (m'.s : ℤ)) = (bif m.flip then 0 else (m.s : ℤ)) := by
    rcases hfl with h | h
    · rw [h, hs]
    · rw [hs, h]; cases m.flip <;> cases m'.flip <;> rfl
  have K' : ((m.K + 1 + m'.jx : ℕ) : ℤ) ≤ (m'.K : ℤ) := by exact_mod_cast hK
  push_cast at K'
  rw [mx_eq m, mx_eq m', my_eq m, my_eq m', τ_eq m, τ_eq m', bx, bY, hcx, hcy, hjy, j0, d0]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Exc

/-- **Named input: the new frame.** For a limit side whose roof drops one tick, a
walk state at column k+1 exists with arm x's roof on grid k+1, and arm x's clock read at k+1 is
the old one (the new core is the translate on `α − b_{m_A}` with clock `m_A + 1`, the delayed
increment). `LeafLimitCell2` proves this (`newMid`, `lowered`). -/
def NewFrame : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.jx = 0 →
  ∃ (R1 : ℚ) (m1 : Mid P v x y (k+1) gy (k+1) R1), clx m1 = clx m

/-- **Named input: fixed lag in the exceptional case.**
Lag and order kept (or lag zero). Asked only: a trace from the visited cell to a cell over the
new projection whose precision is at least `K+1+I` ("the fixed limit mate gives at least 1+I
gains in precision"). No elapsed step is asked, so no τ+2. -/
def ExcFixed : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey → m.my < -1 →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), clx m1 = clx m →
    m1.s = m.s → (m1.flip = m.flip ∨ m.s = 0) →
  ∃ (d kk' : ℕ), CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk') ∧
    m.K + 1 + m1.jx ≤ hmax ((m1.cA.core + m1.N) / 2) + 1 + kk'

/-- **Named input: the resets in the exceptional case.** Lag
changed, or order flipped at positive lag. "In a larger reset with m_B = K−s+1 its transport
parameter is still at least m_B+2. In a smaller reset J ≤ m_B and the other margin gains at
least one." Asked in margin form: both margins and τ at least one larger. -/
def ExcReset : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey → m.my < -1 →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), clx m1 = clx m →
    ¬ (m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)) →
  ∃ (d kk' : ℕ) (t : CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk')),
    m.mx + 1 ≤ (revisit m1 (visitOf (v := v) t)).mx ∧
    m.my + 1 ≤ (revisit m1 (visitOf (v := v) t)).my ∧
    m.τ + 1 ≤ (revisit m1 (visitOf (v := v) t)).τ


/-- **The weaker exceptional case, PROVED UNDER `NewFrame`, `ExcFixed`, `ExcReset`.** In the
fixed-lag branch the gains are counted here (`exc_pays`): τ+1 needs no elapsed step. -/
theorem limitCellExc (frame : NewFrame) (fixed : ExcFixed) (reset : ExcReset) :
    LimitCellExc := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 ⟨kk, hR, hK⟩ j0 cond lo
  obtain ⟨R1, m1, hc⟩ := frame data hk kl arms dx hgy m j0
  by_cases hf : m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)
  · obtain ⟨d, kk', t, hK'⟩ :=
      fixed data hk kl arms dx hgy m d0 hR rfl hK j0 cond lo m1 hc hf.1 hf.2
    let m' : Mid P v x y (k+1) gy (k+1) R := revisit m1 (visitOf (v := v) t)
    have hjy : m'.jy = m.jy := (CWDouble.y_stable m m').1
    have hd : (0 : ℤ) ≤ m'.d0 := show (0 : ℤ) ≤ (d : ℤ) by positivity
    obtain ⟨a, b, e⟩ := exc_pays m m' hf.1 hf.2 hc (yclock_kept m m') hjy j0 d0 hK' hd
    exact ⟨m', hd, a, b, e⟩
  · obtain ⟨d, kk', t, a, b, e⟩ := reset data hk kl arms dx hgy m d0 hR rfl hK j0 cond lo m1 hc hf
    exact ⟨revisit m1 (visitOf (v := v) t), show (0 : ℤ) ≤ (d : ℤ) by positivity, a, b, e⟩

/-- **`LimitCellSplit`, PROVED UNDER `LimitCellMain`, `NewFrame`, `ExcFixed`, `ExcReset`.** -/
theorem limitCellSplit (main : LimitCellMain) (frame : NewFrame) (fixed : ExcFixed)
    (reset : ExcReset) : LimitCellSplit :=
  split_of main (limitCellExc frame fixed reset)

/-- The walk with the limit side from the split inputs. -/
theorem walk_leaves (iw : CWStart.InitialWalk) (main : LimitCellMain) (frame : NewFrame)
    (fixed : ExcFixed) (reset : ExcReset) (joint : CWDouble.JointMove)
    (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) : Integration.Walk :=
  walk_split iw (limitCellSplit main frame fixed reset) joint hd atL

#print axioms exc_case
#print axioms main_of_cell
#print axioms split_of
#print axioms split_of_cell
#print axioms limitAt
#print axioms oneLimit
#print axioms oneMove
#print axioms step
#print axioms limitMoveCell
#print axioms limitMove
#print axioms headLimit
#print axioms walk_split
#print axioms columnWalk_split
#print axioms mx_eq
#print axioms my_eq
#print axioms τ_eq
#print axioms yclock_kept
#print axioms exc_pays
#print axioms limitCellExc
#print axioms limitCellSplit
#print axioms walk_leaves

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitsplit

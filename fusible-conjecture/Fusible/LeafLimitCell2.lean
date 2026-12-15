-- `LeafLimitCell2`: `Leaf_limitcell.LimitCell` ("One limit change") from
-- the trace of the move, with the new frame at column k+1 and the new core proved.
module

public import Fusible.LeafLimitCell
public import Fusible.LeafJointLanding

@[expose] public section

/-! `LimitCell` asks, from the visited cell of a `Mid` state whose arm x is a limit (`jx = 0`)
and whose roof drops one tick, for a real `Mid` with x's roof on grid k+1, both margins one
larger, the moving exception restored and τ two larger. This module proves the part that is
not the walk itself:

* `newMid`: the new walk state exists. Arm x's lowered roof has a ceiling core at column k+1
  (`CWStart.frame_exists`), arm y keeps its core (on grid k or k+1), the two are ordered anew
   and projected (10) by `CWStart.proj_exists`. This covers arm y on grid k, which the
  frame at one column does not.
* `lowered`: the new core is the translate on `α − b_{m_A}` with clock `m_A + 1`, and `α > 1`
  ("Thus 1 cannot move"), from the proved `Leaf_jointlanding.limitLag`.
* `y_clock`: arm y's clock is unchanged.
* `fixed_pays`: with the lag kept, the count (precision at least
  `K+1+I`, one elapsed step, and a positive new run at a zero moving margin) pays
  all four demands of `LimitCell`.

What is left is the walk from the visited cell to the new projection, split as the argument splits
it: `FixedTrace` (fixed lag, and the zero-margin run end) in the argument's
own precision form, and `ResetTrace` (changed witness or increased lag, the resets). Nothing of CWDouble, CWStart, Leaf_onemove, Leaf_limitcell or Leaf_jointlanding
is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitcell2
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
noncomputable section

/-! ## Margins by arm -/

section Margins
variable {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ}

/-- Arm x's margin: the lag counts against it only when x is the smaller side. -/
theorem mx_eq (m : Mid P v x y gx gy c R) :
    m.mx = (m.K : ℤ) - (bif m.flip then (m.s : ℤ) else 0) - (clx m : ℤ) - m.jy := by
  cases hf : m.flip
  · obtain ⟨h1, -, -, h4, -, -⟩ := Mid.arms_false m hf
    have hc : clx m = S3Core.clock c m.cA.p m.cA.i := by unfold clx; rw [hf]; rfl
    rw [h1, h4, hc]; unfold Mid.A0; simp only [cond_false, sub_zero]
  · obtain ⟨h1, -, -, h4, -, -⟩ := Mid.arms_true m hf
    have hc : clx m = S3Core.clock c m.cB.p m.cB.i := by unfold clx; rw [hf]; rfl
    rw [h1, h4, hc]; unfold Mid.B0; simp only [cond_true]

/-- Arm y's margin, with y's clock read as `clx m.swap`. -/
theorem my_eq (m : Mid P v x y gx gy c R) :
    m.my = (m.K : ℤ) - (bif m.flip then 0 else (m.s : ℤ)) - (clx m.swap : ℤ) - m.jx := by
  cases hf : m.flip
  · obtain ⟨-, h2, h3, -, -, -⟩ := Mid.arms_false m hf
    have hc : clx m.swap = S3Core.clock c m.cB.p m.cB.i := by
      unfold clx
      show (bif (!m.flip) then S3Core.clock c m.cB.p m.cB.i else S3Core.clock c m.cA.p m.cA.i) = _
      rw [hf]; rfl
    rw [h2, h3, hc]; unfold Mid.B0; simp only [cond_false]
  · obtain ⟨-, h2, h3, -, -, -⟩ := Mid.arms_true m hf
    have hc : clx m.swap = S3Core.clock c m.cA.p m.cA.i := by
      unfold clx
      show (bif (!m.flip) then S3Core.clock c m.cB.p m.cB.i else S3Core.clock c m.cA.p m.cA.i) = _
      rw [hf]; rfl
    rw [h2, h3, hc]; unfold Mid.A0; simp only [cond_true, sub_zero]

theorem τ_eq (m : Mid P v x y gx gy c R) :
    m.τ = m.d0 + (m.K : ℤ) - (c : ℤ) - m.jx - m.jy := by
  cases hf : m.flip
  · obtain ⟨-, -, h3, h4, -, -⟩ := Mid.arms_false m hf
    rw [h3, h4]; rfl
  · obtain ⟨-, -, h3, h4, -, -⟩ := Mid.arms_true m hf
    rw [h3, h4]; unfold Mid.τ; ring

/-- The same frame with another visit (precision K and time d₀). -/
def revisit {gx' : ℕ} {R1 : ℚ} (m1 : Mid P v x y gx' gy c R1) {R' : ℚ} {K : ℕ} {d0 : ℤ}
    (w : Visit v R' ((m1.cA.core + m1.N) / 2) K d0) : Mid P v x y gx' gy c R' :=
  { m1 with K := K, d0 := d0, visit := w }

/-- The real visit given by a trace from the walk start R. -/
theorem visitOf {R Y' : ℚ} {d kk' : ℕ} (t : CellTrace 2 R d (cellR Y' kk')) :
    Visit v R Y' (hmax Y' + 1 + kk') (d : ℤ) :=
  ⟨R, 0, d, 0, kk', .nil _, t, rfl, by simp, Or.inl rfl⟩

end Margins

/-! ## The new walk state at column k+1 -/

/-- Both arms' grid-k roofs lie in `[Z v, v+1]` at every column `k₀ ≤ k ≤ l` (the preamble of
`CWStart.frame_exists`). -/
theorem roof_bounds {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {k : ℕ} (hk : k0 v n D ≤ k) (kl : k ≤ l) {x : ℚ} (hx : x = V - bit H ∨ x = X + bit H) :
    Z v ≤ roof x k ∧ roof x k ≤ v + 1 := by
  have lH : l < H := by have := data.deep; omega
  have u0 : (0:ℚ) < bit H := bit_pos H
  have uw : bit H < bit l := Theorem6.bit_lt lH
  have infU : InfiniteLeftRank (X + bit l) := data.exactU.1
  have VL : Z v ≤ V := by linarith [data.highF]
  obtain ⟨t, gt, Ft, gt', tv⟩ := CWStart.cap data hk
  obtain ⟨gA, FA, AF⟩ := CWStart.roof_spec (V - bit H) k
  obtain ⟨gB, gB1, gB2⟩ := CWStart.roof_spec (X + bit H) k
  obtain ⟨-, -, -, -, AL, BL, At, Bt⟩ := S3Core.ceilings kl data.gridV data.gridX u0 uw
    data.infiniteV infU VL data.highX gt Ft gt' gA FA AF gB gB1 gB2
  rcases hx with rfl | rfl
  · exact ⟨AL, At.trans tv⟩
  · exact ⟨BL, Bt.trans tv⟩

/-- **A `Mid` from one ceiling core per arm**: order the two by stage and
project (10). The visit is the trivial one to its own projection; `revisit` replaces it. -/
theorem mid_of {P v x y L : ℚ} {gx gy c : ℕ} (ih : IH P) (vL : v < L) {Ax Ay : ℚ}
    (hx : Ax = roof x gx) (hy : Ay = roof y gy)
    (cx : S3Core.CeilingCore P v Ax c) (cy : S3Core.CeilingCore P v Ay c)
    (Lx : L ≤ Ax) (Ly : L ≤ Ay) (xP : Ax ≤ P) (yP : Ay ≤ P) :
    ∃ R1 : ℚ, Nonempty (Mid P v x y gx gy c R1) := by
  rcases le_total cy.stage cx.stage with o | o
  · obtain ⟨s, N, pr⟩ := CWStart.proj_exists ih cx cy o vL Lx Ly yP
    exact ⟨cellR ((cx.core + N) / 2) 0, ⟨⟨Ax, Ay, false, Or.inl ⟨rfl, hx, hy⟩, cx, cy, o, s, N,
      pr, hmax ((cx.core + N) / 2) + 1 + 0, ((0 : ℕ) : ℤ),
      visitOf (CellTrace.nil (cellR ((cx.core + N) / 2) 0))⟩⟩⟩
  · obtain ⟨s, N, pr⟩ := CWStart.proj_exists ih cy cx o vL Ly Lx xP
    exact ⟨cellR ((cy.core + N) / 2) 0, ⟨⟨Ay, Ax, true, Or.inr ⟨rfl, hy, hx⟩, cy, cx, o, s, N,
      pr, hmax ((cy.core + N) / 2) + 1 + 0, ((0 : ℕ) : ℤ),
      visitOf (CellTrace.nil (cellR ((cy.core + N) / 2) 0))⟩⟩⟩

/-- **The new walk state exists**: arm x's roof on grid k+1, arm y's roof where
it was (grid k or k+1), both read at column k+1. -/
theorem newMid {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    {gy : ℕ} (hgy : gy = k ∨ gy = k+1) {R : ℚ} (m : Mid P v x y k gy (k+1) R) :
    ∃ R1 : ℚ, Nonempty (Mid P v x y (k+1) gy (k+1) R1) := by
  have hk1 : k0 v n D ≤ k + 1 := hk.trans (Nat.le_succ k)
  obtain ⟨Ax, cx, hAx⟩ := Leaf_onemove.core_at data hk1 kl arms
  obtain ⟨Ay, cy, hAy, -, -, -⟩ := xcore m.swap
  have xarm : x = V - bit H ∨ x = X + bit H := arms.imp And.left And.left
  have yarm : y = V - bit H ∨ y = X + bit H := by
    rcases arms with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have gyk : k0 v n D ≤ gy ∧ gy ≤ l := by rcases hgy with rfl | rfl <;> constructor <;> omega
  obtain ⟨Lx, xv⟩ := roof_bounds data hk1 kl xarm
  obtain ⟨Ly, yv⟩ := roof_bounds data gyk.1 gyk.2 yarm
  have vL : v < Z v := by rw [ColumnWalkCore.Z_eq]; linarith [bit_pos (hmax v)]
  exact mid_of data.ih vL hAx hAy cx cy (by rw [hAx]; exact Lx) (by rw [hAy]; exact Ly)
    (by rw [hAx]; exact xv.trans data.cut) (by rw [hAy]; exact yv.trans data.cut)

/-! ## The new core and arm y -/

/-- **The new core of arm x**, in `Mid` terms: the old stage `α` (= the old core,
`jx = 0`) is above 1 ("Thus 1 cannot move"), the new stage `S^{I} a'` is `α − b_{m_A}` with
`m_A` the old clock on grid k, and the new clock on column k+1 is `m_A + 1`, which is the old
clock read at column k+1 (the delayed increment). -/
def XLowered {P v x y : ℚ} {k gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) : Prop :=
  1 < m.ex ∧ Splits.sj m1.ex m1.jx = m.ex - bit (clx m - 1) ∧ clx m1 = clx m

/-- `XLowered` holds for every new state, by `Leaf_jointlanding.limitLag`. -/
theorem lowered {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) {gy : ℕ} {R R1 : ℚ}
    (m : Mid P v x y k gy (k+1) R) (j0 : m.jx = 0) (m1 : Mid P v x y (k+1) gy (k+1) R1) :
    XLowered m m1 := by
  obtain ⟨A0, c0, hA0⟩ := Leaf_onemove.core_at data hk kl.le arms
  obtain ⟨A1, cm, hA1, hjm, hem, hcm⟩ := xcore m
  obtain ⟨A2, c2, hA2, hj2, he2, hc2⟩ := xcore m1
  obtain ⟨hp, hs, hi, hcore, hjj⟩ := CWSingle.cc_eq c0 cm (hA0.trans hA1.symm)
  have hj0 : c0.j = 0 := by rw [hjj, hjm, j0]
  have gA : EnxLimit.Grid A0 k := hA0 ▸ (CWStart.roof_spec x k).1
  have e2 : A2 = A0 - bit (k+1) := by rw [hA2, hA0]; linarith
  subst e2
  obtain ⟨a1, st, -, cl⟩ := Leaf_jointlanding.limitLag gA c0 hj0 c2
  have s0 : c0.stage = c0.core := by rw [← c0.run, hj0]; simp [Splits.sj]
  have lift : clx m = S3Core.clock k c0.p c0.i + 1 := by
    rw [← hcm, ← hp, ← hi]; exact ColumnWalkCore.clock_lift c0
  refine ⟨?_, ?_, ?_⟩
  · rw [← hem, ← hcore, ← s0]; exact a1
  · rw [← he2, ← hj2, c2.run, st, lift, s0, hcore, hem, Nat.add_sub_cancel]
  · rw [← hc2, cl, lift]

/-- Arm y keeps its run length, core and clock in a single move. -/
theorem y_clock {P v x y : ℚ} {gx gx' gy c : ℕ} {R R' : ℚ} (m : Mid P v x y gx gy c R)
    (m' : Mid P v x y gx' gy c R') : clx m'.swap = clx m.swap := by
  obtain ⟨A, cy, hA, -, -, hc⟩ := xcore m.swap
  obtain ⟨A', cy', hA', -, -, hc'⟩ := xcore m'.swap
  obtain ⟨hp, -, hi, -, -⟩ := CWSingle.cc_eq cy cy' (hA.trans hA'.symm)
  rw [← hc, ← hc', hp, hi]

/-! ## The named inputs: the walk from the visited cell -/

/-- **Named input, general form: the trace of one limit change.** The setting of
`Leaf_limitcell.LimitCell` (the visited cell `cellR Y kk`, `K = h(Y)+1+kk`, `d₀ = 0`, `jx = 0`,
`Cond`), and any new walk state `m1` at column k+1 (only its frame is read), with the proved
facts `XLowered`. Asked: a trace from the visited cell to a cell over the new projection whose
precision and step count give the four demands of `LimitCell`. -/
def LimitTrace : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
  ∃ (d kk' : ℕ) (t : CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk')),
    m.mx + 1 ≤ (revisit m1 (visitOf t)).mx ∧
    (1 ≤ (revisit m1 (visitOf t)).mx ∨ S3Core.Eligible (revisit m1 (visitOf t)).ex) ∧
    m.my + 1 ≤ (revisit m1 (visitOf t)).my ∧ m.τ + 2 ≤ (revisit m1 (visitOf t)).τ

/-- **Named input 1: fixed lag (zero-margin run end).** As
`LimitTrace`, when the move keeps the lag and the order (or the lag is zero, so the order does
not matter). The required output is a trace whose new precision is at least
`K + 1 + I` ("the fixed limit mate gives at least 1+I gains in precision", I the new run
length), with at least one step (τ's "additional elapsed step"), and, when the moving margin
is zero before the increment (−1 here), a positive new run length ("it must be a run end, with
positive new run length"). -/
def FixedTrace : Prop :=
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
    m.K + 1 + m1.jx ≤ hmax ((m1.cA.core + m1.N) / 2) + 1 + kk' ∧ 1 ≤ d ∧
    (0 ≤ m.mx ∨ 1 ≤ m1.jx)

/-- **Named input 2: the resets.** As `LimitTrace`, when the lag changes, or
the order flips at positive lag (a changed witness or increased lag). A smaller change gains at
least `K−s+2 ≥ J+1` and four net of lag; a larger change has `I = 0` and transport gives
`K−s+(K−m_A)+2` net of lag. Asked in `LimitTrace`'s margin form. -/
def ResetTrace : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    ¬ (m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)) →
  ∃ (d kk' : ℕ) (t : CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk')),
    m.mx + 1 ≤ (revisit m1 (visitOf t)).mx ∧
    (1 ≤ (revisit m1 (visitOf t)).mx ∨ S3Core.Eligible (revisit m1 (visitOf t)).ex) ∧
    m.my + 1 ≤ (revisit m1 (visitOf t)).my ∧ m.τ + 2 ≤ (revisit m1 (visitOf t)).τ

/-! ## The fixed-lag count pays -/

/-- **The fixed-lag count suffices.** Lag kept (order kept, or lag zero), arm y's run
length and clock kept, arm x's clock kept at column k+1 (`XLowered`), new precision at least
`K+1+I`, at least one step, and a positive new run at a zero moving margin: both margins gain
one, the moving margin ends at least one, and τ gains two. -/
theorem fixed_pays {P v x y : ℚ} {gx gx' gy c : ℕ} {R R' : ℚ} (m : Mid P v x y gx gy c R)
    (m' : Mid P v x y gx' gy c R') (hs : m'.s = m.s) (hfl : m'.flip = m.flip ∨ m.s = 0)
    (hcx : clx m' = clx m) (hcy : clx m'.swap = clx m.swap) (hjy : m'.jy = m.jy)
    (j0 : m.jx = 0) (d0 : m.d0 = 0) (hK : m.K + 1 + m'.jx ≤ m'.K) (hd : 1 ≤ m'.d0)
    (mx1 : -1 ≤ m.mx) (run : 0 ≤ m.mx ∨ 1 ≤ m'.jx) :
    m.mx + 1 ≤ m'.mx ∧ 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 2 ≤ m'.τ := by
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
  rw [mx_eq m] at mx1 run ⊢
  rw [mx_eq m', my_eq m, my_eq m', τ_eq m, τ_eq m', bx, bY, hcx, hcy, hjy, j0, d0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Main theorems -/

/-- **`LimitTrace` from the two cases.** The fixed-lag count is `fixed_pays`; arm y keeps its
run length (`CWDouble.y_stable`) and clock (`y_clock`); arm x's clock is kept (`XLowered`). -/
theorem limitTrace (fixed : FixedTrace) (reset : ResetTrace) : LimitTrace := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1 low
  by_cases hf : m1.s = m.s ∧ (m1.flip = m.flip ∨ m.s = 0)
  · obtain ⟨d, kk', t, hK', hd, run⟩ :=
      fixed data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hf.1 hf.2
    refine ⟨d, kk', t, ?_⟩
    have mx1 : -1 ≤ m.mx := by
      rcases cond with h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · omega
      · omega
      · omega
      · exact h
    have hjy : (revisit m1 (visitOf t)).jy = m.jy := by
      obtain ⟨jy, -⟩ := CWDouble.y_stable m m1; exact jy
    obtain ⟨a, b, c, e⟩ := fixed_pays m (revisit m1 (visitOf t)) hf.1 hf.2 low.2.2
      (y_clock m (revisit m1 (visitOf t))) hjy j0 d0 hK'
      (show (1 : ℤ) ≤ (d : ℤ) by exact_mod_cast hd) mx1 run
    exact ⟨a, Or.inl b, c, e⟩
  · exact reset data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hf

/-- **`Leaf_limitcell.LimitCell`, PROVED UNDER `LimitTrace`.** The new state at
column k+1 exists (`newMid`), its x core is the lowered one (`lowered`), and the trace gives the
visit. -/
theorem limitCell (tr : LimitTrace) : Leaf_limitcell.LimitCell := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 ⟨kk, hR, hK⟩ j0 cond
  obtain ⟨R1, ⟨m1⟩⟩ := newMid data hk kl arms hgy m
  have low := lowered data hk kl arms dx m j0 m1
  obtain ⟨d, kk', t, a, b, c, e⟩ := tr data hk kl arms dx hgy m d0 hR rfl hK j0 cond m1 low
  exact ⟨revisit m1 (visitOf t), show (0 : ℤ) ≤ (d : ℤ) by positivity, a, b, c, e⟩

/-- `LimitCell` from the two cases. -/
theorem limitCell_cases (fixed : FixedTrace) (reset : ResetTrace) : Leaf_limitcell.LimitCell :=
  limitCell (limitTrace fixed reset)

/-- `Leaf_onemove.OneLimit` and `CWDouble.OneMove`, through `Leaf_limitcell`. -/
theorem oneLimit (fixed : FixedTrace) (reset : ResetTrace) : Leaf_onemove.OneLimit :=
  Leaf_limitcell.oneLimit (limitCell_cases fixed reset)

theorem oneMove (fixed : FixedTrace) (reset : ResetTrace) : CWDouble.OneMove :=
  Leaf_limitcell.oneMove (limitCell_cases fixed reset)

/-- `Leaf_limitmove.LimitMoveCell`, through `Leaf_limitcell`. -/
theorem limitMoveCell (fixed : FixedTrace) (reset : ResetTrace) :
    Leaf_limitmove.LimitMoveCell :=
  Leaf_limitcell.limitMoveCell (limitCell_cases fixed reset)

/-- **Walk** with `LimitCell` replaced by the two trace cases. -/
theorem walk_leaves5 (iw : CWStart.InitialWalk) (fixed : FixedTrace) (reset : ResetTrace)
    (joint : CWDouble.JointMove) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  Leaf_limitcell.walk_leaves4 iw (limitCell_cases fixed reset) joint hd atL

#print axioms mx_eq
#print axioms my_eq
#print axioms τ_eq
#print axioms roof_bounds
#print axioms mid_of
#print axioms newMid
#print axioms lowered
#print axioms y_clock
#print axioms fixed_pays
#print axioms limitTrace
#print axioms limitCell
#print axioms limitCell_cases
#print axioms oneLimit
#print axioms oneMove
#print axioms limitMoveCell
#print axioms walk_leaves5

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_limitcell2

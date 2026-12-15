module

public import Fusible.LeafRungHeight
public import Fusible.LeafJointSmall
public import Fusible.LeafJointSmaller

@[expose] public section

/-! # `LeafDispShape` · `Leaf_descent.DispShape`

`DispShape` is the only input left of `Leaf_rungheight.fixedTrace_of_shape`. It says that at a
one-limit change on arm x (old core `a = m.ex` with no run, new core `a' = m1.ex` with run length
`I = m1.jx`), the projection drops by one bit, `Y − Y' = b_{ctop − I}`, and for `I ≥ 1` the new
projection is deep: `ctop − I + 1 ≤ h(Y')`, with `I ≤ ctop`.

**MISMATCH.** As typed, `DispShape` is false in the case 1: arm x stays the
larger side at the same positive lag but the first witness changes. Example: b = 1, a = 33/16,
s = 1, m_A = 5, a' = 65/32, N = 67/32, N' = 33/16, so Y − Y' = b_5, not b_6. The argument's
displacement is claimed only for a kept witness. The corrected type `DispShapeKept` adds
`Kept m m1` and is proved with no hypothesis; FixedWalk is rebuilt on it, with case 1 as the named
input `ChangedWitness`.

* **The core drop (`core_drop`).** `XLowered` gives `S^I a' = a − b_{m_A}`.
  For `I ≥ 1` the new clock bounds the run (`CeilingCore.run_clock`: `h(a') + I + 1 ≤ m_A + 1`), and
  the old core `a`, a limit, cannot lie strictly inside the run of `a'` (`Leaf_rungheight.run_no_limit`),
  so `Z a' ≤ a`. Since `S^I a' = Z a' − b_{h(a')+I}` (`Theorem6.sj_bit`) the two bounds meet:
  `h(a') + I = m_A` and `Z a' = a` ("a new run of length I > 0 ends at α"). In every case
  `a − a' = b_{m_A − I}`.
* **The displacement (`disp`).** Arm y keeps its core (`CWDouble.y_stable`). On the
  smaller side (10) with the same larger core and lag gives `N − N' = (b − b')/2^s`, so Y drops by
  `b_{m_A − I}/2^{s+1}`. On an order crossing both lags are zero, `N = b+1`, and Y drops by
  `(a − a')/2`. On the larger side Y drops by `(a − a')/2` when the witness is kept (`Kept`; always at
  lag 0, `kept_lag0`).
* **The depth (`deep`).** Both mates of a walk state are limit cores (`baseOf` is the
  core), so Y has left rank two (`S3Link.midpoint_rank_two`). Nothing in `(Y', Y' + b_{h(Y')}]` has
  rank two (`Leaf_jointsmall.run_rank_two`: the run of Y' and its end). So `Y − Y' = b_c` forces
  `b_c > b_{h(Y')}`, i.e. `c + 1 ≤ h(Y')`.

Nothing is restated: states are `CWDouble.Mid`, the binders are `Leaf_descent.AtShift`, the moved bit
is `Leaf_chains.ctop`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_dispshape
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_lt)
open ColumnWalkCore (k0 baseOf)
open CWDouble (Mid Cond)
open Leaf_onemove (clx xcore)
open Leaf_limitcell2 (XLowered)
open Leaf_chains (ctop)
open Leaf_twoarmwalk (Chain chain_walk)
open Leaf_chains (chain_trans)
open Leaf_descent (DispShape AtShift proj_base mid_limit mid_N_le two_bit_succ two_gap_bit
  ladder_descent limit_visit)
open Leaf_rungheight (NonRun RunDownAt DescentAt)
noncomputable section

/-! ## Bits -/

theorem bit_div_two (n : ℕ) : bit n / 2 = bit (n + 1) := (Theorem6.bit_succ n).symm

theorem bit_div_pow (n s : ℕ) : bit n / 2 ^ s = bit (n + s) := by
  show (1:ℚ) / 2 ^ n / 2 ^ s = 1 / 2 ^ (n + s)
  rw [pow_add, div_div]

/-! ## The core drop -/

/-- **The moved core drops by one bit.** At a one-limit change on arm x
(`m.jx = 0`, `XLowered`), the old and new cores differ by `b_{m_A − I}` where `m_A = clx m − 1` and
`I = m1.jx`, and `I + 1 ≤ clx m`. For `I ≥ 1` the new run ends exactly at the old core
(`h(a') + I = m_A`). -/
theorem core_drop {P v x y : ℚ} {k gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) (low : XLowered m m1) :
    m.ex - m1.ex = bit (clx m - 1 - m1.jx) ∧ m1.jx + 1 ≤ clx m := by
  obtain ⟨-, hrun, hclx⟩ := low
  obtain ⟨A, cx, -, -, he, hc⟩ := xcore m
  obtain ⟨A1, cx1, -, hj1, he1, hc1⟩ := xcore m1
  have cpos : 1 ≤ clx m := by rw [← hc]; exact Leaf_jointsmaller.clock_pos cx
  rcases Nat.eq_zero_or_pos m1.jx with I0 | Ipos
  · rw [I0] at hrun ⊢
    have e0 : Splits.sj m1.ex 0 = m1.ex := by simp [Splits.sj]
    rw [e0] at hrun
    refine ⟨?_, by omega⟩
    rw [Nat.sub_zero]; linarith
  · have rc := cx1.run_clock (by rw [hj1]; exact Ipos)
    rw [hj1, he1, hc1, hclx] at rc
    have la := cx.limit
    rw [he] at la
    have la' := cx1.limit
    rw [he1] at la'
    set a := m.ex with ha
    set a' := m1.ex with ha'
    set I := m1.jx with hI
    have sb := Theorem6.sj_bit a' I
    have hZ : Theorem6.Z a' = a' + bit (hmax a') := by
      show a' + 2 * gapOf a' = a' + bit (hmax a'); rw [two_gap_bit]
    have b1 : bit (hmax a' + I) ≤ bit (hmax a') := bit_le (by omega)
    have bm := bit_pos (clx m - 1)
    have a'a : a' ≤ a := by linarith
    have Za : Theorem6.Z a' ≤ a := by
      by_contra hlt
      push Not at hlt
      have e := Leaf_rungheight.run_no_limit la'.1 la.1 la.2.2 a'a hlt
      linarith
    have le1 : bit (hmax a' + I) ≤ bit (clx m - 1) := by linarith
    have ge := Leaf_rungheight.bit_ge_of_le le1
    have eq : hmax a' + I = clx m - 1 := by omega
    rw [eq] at sb
    refine ⟨?_, by omega⟩
    rw [show clx m - 1 - I = hmax a' by omega]
    linarith

/-! ## The corrected type and the `LeafChangedWitness` input -/

/-- The fixed-lag condition on top of FixedWalk's binders ("otherwise", the
complement of case 1): when arm x is the larger side before and after, the first
witness is kept. At lag 0 it always holds (`N = b + 1`). -/
def Kept {P v x y : ℚ} {k gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) : Prop :=
  m.flip = false → m1.flip = false → m1.N = m.N

/-- **`DispShapeKept`: `Leaf_descent.DispShape` with the witness kept.** Same binders and conclusion as `DispShape`, plus `Kept m m1`. `DispShape` itself is
stronger than the argument: in case 1 (changed witness at the same lag) Y drops by more than one bit. -/
def DispShapeKept : Prop := ∀ {k : ℕ}, AtShift (k := k) fun m m1 Y _ =>
  Kept m m1 →
  (m1.jx = 0 → Y - (m1.cA.core + m1.N) / 2 = bit (ctop m)) ∧
  (1 ≤ m1.jx → Y - (m1.cA.core + m1.N) / 2 = bit (ctop m - m1.jx) ∧
    ctop m - m1.jx + 1 ≤ hmax ((m1.cA.core + m1.N) / 2) ∧ m1.jx ≤ ctop m)

/-- **Named input `ChangedWitness`.** FixedWalk's conclusion in the
argument's case 1: arm x stays the larger side, the lag is positive and unchanged, and the first
witness changes (`N(b,a') ≤ a`; at lag 0 the witness is always kept, `kept_lag0`). The argument
treats it by the estimate ("with a changed witness … use the two estimates in … a larger
change has I = 0 and transport gives at least K − s + (K − m_A) + 2 net of lag"), not by the
fixed-lag displacement. Concrete instance: b = 1, a = 33/16, s = 1, m_A = 5, a' = 65/32. -/
def ChangedWitness : Prop := ∀ {k : ℕ}, AtShift (k := k) fun m m1 Y kk =>
  m.flip = false → m1.flip = false → 0 < m.s → m1.N ≠ m.N →
  ∃ (d kk' : ℕ), CellTrace 2 (cellR Y kk) d (cellR ((m1.cA.core + m1.N) / 2) kk') ∧
    m.K + 1 + m1.jx ≤ hmax ((m1.cA.core + m1.N) / 2) + 1 + kk' ∧ 1 ≤ d

/-! ## The displacement -/

theorem proj_eq {P v x y R : ℚ} {gx gy c : ℕ} (m : Mid P v x y gx gy c R) :
    m.N - m.cA.core = (m.cB.core + 1 - T^[m.s] m.cA.core) / 2 ^ m.s :=
  m.proj.2.2.2.2.1

theorem proj_eq0 {P v x y R : ℚ} {gx gy c : ℕ} (m : Mid P v x y gx gy c R) (s0 : m.s = 0) :
    m.N = m.cB.core + 1 := by
  have e := proj_eq m
  rw [s0] at e
  simp only [Function.iterate_zero, id_eq, pow_zero, div_one] at e
  linarith

/-- **The fixed-lag displacement.** With the moved core dropping by
`b_{clx m − 1 − I}`, arm y unchanged (`CWDouble.y_stable`), the lag fixed (or both lags zero on an
order crossing) and the witness kept on the larger side at positive lag, the projection drops by
`b_{ctop − I}`. At lag 0 on the larger side the witness is `b + 1` before and after. -/
theorem disp {P v x y : ℚ} {k gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) (hs : m1.s = m.s) (hfl : m1.flip = m.flip ∨ m.s = 0)
    (drop : m.ex - m1.ex = bit (clx m - 1 - m1.jx)) (cI : m1.jx + 1 ≤ clx m)
    (kw : Kept m m1) :
    (m.cA.core + m.N) / 2 - (m1.cA.core + m1.N) / 2 = bit (ctop m - m1.jx) := by
  have hey := (CWDouble.y_stable m m1).2
  have half : (m.ex - m1.ex) / 2 = bit (clx m - m1.jx) := by
    rw [drop, bit_div_two]; congr 1; omega
  cases hf : m.flip <;> cases hf1 : m1.flip
  · -- arm x is the larger side before and after
    obtain ⟨-, -, -, -, e, e'⟩ := Mid.arms_false m hf
    obtain ⟨-, -, -, -, e1, e1'⟩ := Mid.arms_false m1 hf1
    have ct : ctop m = clx m := by simp [ctop, hf]
    have hN : m1.N = m.N := kw hf hf1
    rw [ct, ← half, hN, e, e1]; ring
  · -- order crossing from the larger side: both lags zero
    have s0 : m.s = 0 := by
      rcases hfl with h | h
      · simp [hf, hf1] at h
      · exact h
    obtain ⟨-, -, -, -, e, e'⟩ := Mid.arms_false m hf
    obtain ⟨-, -, -, -, e1, e1'⟩ := Mid.arms_true m1 hf1
    have ct : ctop m = clx m := by simp [ctop, hf]
    rw [ct, ← half, proj_eq0 m s0, proj_eq0 m1 (hs.trans s0), e, e1, ← e', ← e1', hey]; ring
  · -- order crossing from the smaller side: both lags zero
    have s0 : m.s = 0 := by
      rcases hfl with h | h
      · simp [hf, hf1] at h
      · exact h
    obtain ⟨-, -, -, -, e, e'⟩ := Mid.arms_true m hf
    obtain ⟨-, -, -, -, e1, e1'⟩ := Mid.arms_false m1 hf1
    have ct : ctop m = clx m := by simp [ctop, hf, s0]
    rw [ct, ← half, proj_eq0 m s0, proj_eq0 m1 (hs.trans s0), e, e1, ← e', ← e1', hey]; ring
  · -- arm x is the smaller side before and after: (10) with the same larger core and lag
    obtain ⟨-, -, -, -, e, e'⟩ := Mid.arms_true m hf
    obtain ⟨-, -, -, -, e1, e1'⟩ := Mid.arms_true m1 hf1
    have ct : ctop m = clx m + m.s := by simp [ctop, hf]
    have hcA : m1.cA.core = m.cA.core := by rw [← e', ← e1', hey]
    have p := proj_eq m
    have p1 := proj_eq m1
    rw [hs, hcA] at p1
    have h1 : m.N = m.cA.core + (m.cB.core + 1 - T^[m.s] m.cA.core) / 2 ^ m.s := by linarith
    have h2 : m1.N = m.cA.core + (m1.cB.core + 1 - T^[m.s] m.cA.core) / 2 ^ m.s := by linarith
    have q : (m.cA.core + m.N) / 2 - (m1.cA.core + m1.N) / 2 =
        (m.cB.core - m1.cB.core) / 2 ^ m.s / 2 := by
      rw [hcA, h1, h2]; ring
    rw [q, ← e, ← e1, drop, bit_div_pow, bit_div_two, ct]
    congr 1; omega

/-! ## The depth of the new projection -/

/-- **The fixed limit mate only adds height.** Both mates of a walk state are limit
cores, so Y has left rank two (`S3Link.midpoint_rank_two`). Nothing in `(Y', Y' + b_{h(Y')}]` has
rank two (`Leaf_jointsmall.run_rank_two`). So if `Y − Y' = b_c` then `c + 1 ≤ h(Y')`. -/
theorem deep {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {x y R R1 : ℚ} {gx gy c gx' gy' c' : ℕ} (m : Mid P v x y gx gy c R)
    (m1 : Mid P v x y gx' gy' c' R1) {e : ℕ}
    (hd : (m.cA.core + m.N) / 2 - (m1.cA.core + m1.N) / 2 = bit e) :
    e + 1 ≤ hmax ((m1.cA.core + m1.N) / 2) := by
  have r2 := S3Link.midpoint_rank_two data.ih m.cA.limit.1 m.proj (mid_N_le data m)
    (Or.inl ⟨m.cA.limit, m.cB.limit⟩)
  have fY' := (proj_base m1).1
  by_contra hlt
  push Not at hlt
  have b1 : bit e ≤ bit (hmax ((m1.cA.core + m1.N) / 2)) := bit_le (by omega)
  have b2 : bit (hmax ((m1.cA.core + m1.N) / 2)) =
      1 / 2 ^ hmax ((m1.cA.core + m1.N) / 2) := rfl
  have bp := bit_pos e
  exact Leaf_jointsmall.run_rank_two fY' (by linarith) (by linarith) r2

/-- At lag 0 the witness is always kept: `N = b + 1` before and after, with b unchanged. -/
theorem kept_lag0 {P v x y : ℚ} {k gy : ℕ} {R R1 : ℚ} (m : Mid P v x y k gy (k+1) R)
    (m1 : Mid P v x y (k+1) gy (k+1) R1) (hs : m1.s = m.s) (s0 : m.s = 0) : Kept m m1 := by
  intro hf hf1
  have hey := (CWDouble.y_stable m m1).2
  obtain ⟨-, -, -, -, -, e'⟩ := Mid.arms_false m hf
  obtain ⟨-, -, -, -, -, e1'⟩ := Mid.arms_false m1 hf1
  rw [proj_eq0 m s0, proj_eq0 m1 (hs.trans s0), ← e', ← e1', hey]

/-! ## The corrected DispShape -/

/-- **`DispShapeKept`, PROVED (no hypothesis).** -/
theorem dispShapeKept : DispShapeKept := by
  intro k P v X V r n D l H data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1 low
    hs hfl kw
  obtain ⟨drop, cI⟩ := core_drop m m1 low
  have hd0 := disp m m1 hs hfl drop cI kw
  have hd := hd0
  rw [hY] at hd
  have ctI : clx m ≤ ctop m := by
    unfold ctop; cases hf : m.flip <;> simp
  refine ⟨fun I0 => ?_, fun _ => ⟨hd, ?_, by omega⟩⟩
  · rw [I0, Nat.sub_zero] at hd; exact hd
  · have := deep data m m1 hd0
    omega

/-! ## Built into the consumer: FixedWalk

`Leaf_descent.fixedWalk_of_disp` and `Leaf_rungheight.highRank` take `DispShape` for all states at
once, so they cannot be fed a shape that holds only where the witness is kept. Their proofs use it
at one state only; `high_at` and `walk_at` are those two proofs with the one state's shape facts as
arguments (proof steps reused verbatim, no definition restated). -/

/-- `Leaf_rungheight.highRank` at one state, from that state's shape facts. -/
theorem high_at {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : ColumnWalkCore.roof x (k+1) + bit (k+1) = ColumnWalkCore.roof x k)
    {gy : ℕ} {R : ℚ} (m : Mid P v x y k gy (k+1) R) {Y : ℚ} {kk : ℕ}
    (hR : R = cellR Y kk) (hY : (m.cA.core + m.N) / 2 = Y) (hK : m.K = hmax Y + 1 + kk)
    (j0 : m.jx = 0) (cond : Cond m.jx m.jy m.mx m.my m.ex m.ey)
    {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1)
    (c1 : 1 ≤ m1.jx → Y - (m1.cA.core + m1.N) / 2 = bit (ctop m - m1.jx) ∧
      ctop m - m1.jx + 1 ≤ hmax ((m1.cA.core + m1.N) / 2) ∧ m1.jx ≤ ctop m)
    (I1 : 1 ≤ m1.jx) :
    ∃ (d kk' : ℕ), CellTrace 2 (cellR Y kk) d (cellR ((m1.cA.core + m1.N) / 2) kk') ∧
      m.K + 1 + m1.jx ≤ hmax ((m1.cA.core + m1.N) / 2) + 1 + kk' ∧ 1 ≤ d := by
  obtain ⟨disp, deep, Ic⟩ := c1 I1
  have split := Leaf_chains.shift_split data hk kl arms dx m j0 cond m1
  have cK : ctop m ≤ m.K + 1 := by rcases split with h | ⟨h, -⟩ <;> omega
  obtain ⟨fY, Y1⟩ := proj_base m
  have nsY := mid_limit data m
  have ns' := mid_limit data m1
  rw [hY] at fY Y1 nsY
  obtain ⟨fY', Y'1⟩ := proj_base m1
  subst hR
  set Y' := (m1.cA.core + m1.N) / 2 with hY'
  set c := ctop m - m1.jx with hc
  have gY : EnxLimit.Grid Y m.K := Splits.gridF fY (by omega)
  have gY' : EnxLimit.Grid Y' m.K := by
    have e : Y' = Y - bit c := by linarith
    rw [e]
    exact gSub gY (gPow _ _ (by omega))
  have Y'Y : Y' < Y := by linarith [bit_pos c]
  obtain ⟨u, t, d1, ch1, fu, nu, yu, uY, alt, hYu, e⟩ :=
    (Leaf_rungheight.run_down fY : RunDownAt Y) Y1 nsY m.K (by omega) Y' fY' ns' Y'1.le Y'Y gY'
  have bc : 2 * bit (hmax Y') ≤ bit c := by
    rw [← two_bit_succ c]
    linarith [bit_le (show c + 1 ≤ hmax Y' by omega)]
  have bY := bit_pos (hmax Y)
  rcases yu.lt_or_eq with yu' | uy
  · have nru : NonRun u := by
      rcases alt with h | h
      · exact absurd h (ne_of_gt yu')
      · exact h
    have far : bit (c + t) ≤ u - Y' := by
      rcases Nat.eq_zero_or_pos t with t0 | tpos
      · rw [t0, Nat.add_zero] at hYu
        rw [t0, Nat.add_zero]
        rw [hYu] at e
        linarith
      · rcases lt_trichotomy (hmax u) (c + 1) with hlt | heq | hgt
        · exfalso
          have b1 : bit (hmax Y) ≤ bit (hmax u + 1) := bit_le (by omega)
          have b2 := two_bit_succ (hmax u)
          have b3 : bit c ≤ bit (hmax u) := bit_le (by omega)
          linarith
        · have b1 : 2 * bit (hmax Y) = bit (c + t) := by
            rw [show hmax Y = c + t + 1 by omega]; exact two_bit_succ _
          have b2 : 2 * bit (hmax u) = bit c := by rw [heq]; exact two_bit_succ c
          linarith
        · have b1 : bit (hmax u) ≤ bit (c + 2) := bit_le (by omega)
          have b2 := two_bit_succ (c + 1)
          have b3 := two_bit_succ c
          have b4 : bit (c + t) ≤ bit (c + 1) := bit_le (by omega)
          linarith
    obtain ⟨q, d2, ch2, hq, hd⟩ := (Leaf_rungheight.descent fu : DescentAt u) (by linarith) nu nru (m.K + t)
      (by omega) Y' fY' ns' Y'1.le yu' (gUp gY' (by omega)) (c + t) far
    obtain ⟨d', n', tr, dd, qq⟩ := chain_walk (chain_trans ch1 ch2) kk (by omega)
    exact ⟨d', n', tr, by omega, by omega⟩
  · exfalso
    rw [← uy] at e
    linarith

/-- `Leaf_descent.fixedWalk_of_disp` at one state, from that state's shape facts. -/
theorem walk_at {P v X V r : ℚ} {n D l H k : ℕ} (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : ColumnWalkCore.roof x (k+1) + bit (k+1) = ColumnWalkCore.roof x k)
    {gy : ℕ} {R : ℚ} (m : Mid P v x y k gy (k+1) R) {Y : ℚ} {kk : ℕ}
    (hR : R = cellR Y kk) (hY : (m.cA.core + m.N) / 2 = Y) (hK : m.K = hmax Y + 1 + kk)
    (j0 : m.jx = 0) (cond : Cond m.jx m.jy m.mx m.my m.ex m.ey)
    {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1)
    (c0 : m1.jx = 0 → Y - (m1.cA.core + m1.N) / 2 = bit (ctop m))
    (c1 : 1 ≤ m1.jx → Y - (m1.cA.core + m1.N) / 2 = bit (ctop m - m1.jx) ∧
      ctop m - m1.jx + 1 ≤ hmax ((m1.cA.core + m1.N) / 2) ∧ m1.jx ≤ ctop m) :
    ∃ (d kk' : ℕ), CellTrace 2 R d (cellR ((m1.cA.core + m1.N) / 2) kk') ∧
      m.K + 1 + m1.jx ≤ hmax ((m1.cA.core + m1.N) / 2) + 1 + kk' ∧ 1 ≤ d := by
  have high := high_at data hk kl arms dx m hR hY hK j0 cond m1 c1
  have split := Leaf_chains.shift_split data hk kl arms dx m j0 cond m1
  obtain ⟨fY, Y1⟩ := proj_base m
  have nsY := mid_limit data m
  have ns' := mid_limit data m1
  rw [hY] at fY Y1 nsY
  obtain ⟨fY', Y'1⟩ := proj_base m1
  subst hR
  set Y' := (m1.cA.core + m1.N) / 2 with hY'
  have gY : EnxLimit.Grid Y m.K := Splits.gridF fY (by omega)
  rcases Nat.eq_zero_or_pos m1.jx with I0 | I1
  · -- I = 0: one limit move, then the grid visit
    have disp := c0 I0
    have cK : ctop m ≤ m.K := by rcases split with h | ⟨-, h⟩ <;> omega
    have le : Y' ≤ Y - bit (hmax Y + 1 + kk) := by
      rw [← hK]; have := bit_le cK; linarith
    have gY' : EnxLimit.Grid Y' m.K := by
      have e : Y' = Y - bit (ctop m) := by linarith
      rw [e]; exact gSub gY (gPow _ _ cK)
    obtain ⟨d, n', t, hp, hd⟩ := limit_visit fY Y1.le nsY fY' Y'1.le le gY' (by omega)
    exact ⟨d, n', t, by omega, hd⟩
  · obtain ⟨disp, deep, Ic⟩ := c1 I1
    rcases Nat.lt_or_ge (ctop m - m1.jx + 1) (hmax Y') with hgt | hle
    · exact high I1
    · -- the ladder case: h(Y') = ctop − I + 1, so Y − Y' = b_{h−1} = 2 b_h
      have hh : hmax Y' = ctop m - m1.jx + 1 := by omega
      have top : Y = Y' + 2 * bit (hmax Y') := by
        rw [hh, two_bit_succ]; linarith
      have cK : ctop m ≤ m.K + 1 := by rcases split with h | ⟨h, -⟩ <;> omega
      obtain ⟨d, ch, hd⟩ := ladder_descent fY' (by linarith) ns' Y'1.le fY top gY (by omega)
      obtain ⟨d', n', t, dd, qq⟩ := chain_walk ch kk (by omega)
      exact ⟨d', n', t, by omega, by omega⟩

/-- **`Leaf_fixedtrace.FixedWalk`, PROVED UNDER `ChangedWitness`.** Kept
witness: `dispShapeKept` and `walk_at`. Changed witness: `ChangedWitness`. -/
theorem fixedWalk (cw : ChangedWitness) : Leaf_fixedtrace.FixedWalk := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hs hfl
  by_cases kw : Kept m m1
  · obtain ⟨c0, c1⟩ := dispShapeKept data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl kw
    exact walk_at data hk kl arms dx m hR hY hK j0 cond m1 c0 c1
  · have spos : 0 < m.s := by
      rcases Nat.eq_zero_or_pos m.s with s0 | h
      · exact absurd (kept_lag0 m m1 hs s0) kw
      · exact h
    unfold Kept at kw
    push Not at kw
    obtain ⟨hf, hf1, hN⟩ := kw
    have h := cw data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl
    beta_reduce at h
    subst hR
    exact h hf hf1 spos hN

/-- **`Leaf_limitcell2.FixedTrace`, PROVED UNDER `ChangedWitness`** (`Leaf_fixedtrace.fixedTrace`). -/
theorem fixedTrace (cw : ChangedWitness) : Leaf_limitcell2.FixedTrace :=
  Leaf_fixedtrace.fixedTrace (fixedWalk cw)

#print axioms bit_div_pow
#print axioms core_drop
#print axioms proj_eq0
#print axioms disp
#print axioms deep
#print axioms kept_lag0
#print axioms dispShapeKept
#print axioms high_at
#print axioms walk_at
#print axioms fixedWalk
#print axioms fixedTrace

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_dispshape

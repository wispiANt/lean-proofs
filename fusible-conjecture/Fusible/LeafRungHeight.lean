module

public import Fusible.LeafDescent

@[expose] public section

/-! # `LeafRungHeight` · the limit descent and HighRank

`Leaf_descent` proved FixedWalk under `DispShape` and `HighRank`. HighRank (Y lies rank ≥ 3 above the
new projection Y') was thought to need a ladder of ladder limits, and so the rank-2 height step
`h(w + 2 b_{h(w)}) = h(w) + 1` on the rungs. That step is not needed. The walk's own limit process
gives the bound directly:

* `land_limit`: from a limit z at precision P that is **not a run limit** (`NonRun z`: z ≠ Z v for
  every positive fusible v; "a limit above 1 without rank two is exactly Z_run y"), the
  landing `z − b_P` is again a limit, of height at least P + 1. So one step gains at least two
  ("a two-limit midpoint gains at least two"). If the landing were a successor, its run
  would end at z.
* `run_down`: from a run limit, the walk runs down the run-limit ladder below it, one place per rung
  (`SE1.lim_full`), to the first base u that is not a run limit or is the target.
* `descent` (well-founded induction over the fusible numbers): from a non-run limit z at precision P
  to any limit y ≥ 1 on grid P with `z − y ≥ b_c`, the chain arrives with precision ≥ 2P + 2 − c.
  The ladder case (`Leaf_descent.ladder_descent`, 2K + 3 − h) is the equality case.
* `highRank : DispShape → HighRank`: with `Y − Y' = b_c` and `h(Y') ≥ c + 1` (DispShape), `run_down`
  then `descent` give precision ≥ 2K + 2 − c ≥ K + 1 + I, because `ctop ≤ K + 1`
  (`Leaf_chains.shift_split`).

So `fixedWalk_of_shape : DispShape → Leaf_fixedtrace.FixedWalk`. Nothing is restated: chains are
`Leaf_twoarmwalk.Chain`, run limits `Theorem6.Z`, states `CWDouble.Mid`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rungheight
open GapA2 Cell EnxLimit
open Theorem6 (bit bit_pos bit_le bit_lt)
open ColumnWalkCore (k0)
open CWDouble (Mid Cond)
open Leaf_limitcell2 (XLowered)
open Leaf_twoarmwalk (Chain chain_walk)
open Leaf_chains (ctop chain_trans)
open Leaf_descent (DispShape HighRank proj_base mid_limit two_bit_succ two_gap_bit)
noncomputable section

/-- **Not a run limit.** z is not `Z v = v + 2 m(v)` for any positive fusible v. Two limit
mates, or one of rank at least two, give such a midpoint. -/
def NonRun (z : ℚ) : Prop := ∀ v : ℚ, IsFusible v → 0 < v → z ≠ Theorem6.Z v

/-! ## Grid and bit facts -/

theorem bit_ge_of_le {a b : ℕ} (h : bit a ≤ bit b) : b ≤ a := by
  by_contra hc
  push Not at hc
  exact (not_le.mpr (bit_lt hc)) h

theorem bit_gt_of_lt {a b : ℕ} (h : bit a < bit b) : b < a := by
  by_contra hc
  push Not at hc
  exact (not_lt.mpr (bit_le hc)) h

/-- `b_k` is off every coarser grid: `x` and `x + b_k` are never both on grid n < k. -/
theorem off_grid {x : ℚ} {n k : ℕ} (nk : n < k) (gx : EnxLimit.Grid x n)
    (gz : EnxLimit.Grid (x + bit k) n) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨P, hP⟩ := gUp gx (show n ≤ m by omega)
  obtain ⟨Q, hQ⟩ := gUp gz (show n ≤ m by omega)
  exact SE1.not_grid P Q le_rfl hP hQ rfl

/-- A limit lies on grid `h − 1` (ENX Cor 2.17, `EnxLimit.enxLimitDyadic`). -/
theorem lim_grid {z : ℚ} (fz : IsFusible z) (z0 : 0 < z) (ns : ¬ IsSucc z) :
    EnxLimit.Grid z (hmax z - 1) :=
  EnxLimit.enxLimitDyadic z fz z0 ns

/-- A fusible number lies on grid `h` (its tallest tree). -/
theorem fus_grid {x : ℚ} (fx : IsFusible x) : EnxLimit.Grid x (hmax x) :=
  (fusH_hmax fx).dyadic_self

/-! ## Runs -/

/-- A successor has the run limit of its predecessor: `Z (s p) = Z p`. -/
theorem Z_succ {F : ℚ} (hF : IsSucc F) :
    ∃ p, IsFusible p ∧ p < F ∧ Theorem6.Z F = Theorem6.Z p := by
  obtain ⟨p, fp, e, g, -⟩ := MonP.succ_facts hF
  refine ⟨p, fp, by rw [e]; linarith [gapOf_pos p], ?_⟩
  show F + 2 * gapOf F = p + 2 * gapOf p
  linarith

/-- Every run limit above 1 is the run limit of a limit (the base of the run). -/
theorem zbase : ∀ v : ℚ, IsFusible v → 0 < v → 1 < Theorem6.Z v →
    ∃ w, IsFusible w ∧ 0 < w ∧ ¬ IsSucc w ∧ Theorem6.Z w = Theorem6.Z v := by
  intro v fv
  let motive (s : {z : ℚ // IsFusible z}) : Prop :=
    0 < s.1 → 1 < Theorem6.Z s.1 →
      ∃ w, IsFusible w ∧ 0 < w ∧ ¬ IsSucc w ∧ Theorem6.Z w = Theorem6.Z s.1
  suffices all : ∀ s, motive s from all ⟨v, fv⟩
  intro s
  refine WellFounded.induction (C := motive) wellFounded_lt s ?_
  rintro ⟨x, fx⟩ ih x0 zx
  change 0 < x at x0
  change 1 < Theorem6.Z x at zx
  change ∃ w, IsFusible w ∧ 0 < w ∧ ¬ IsSucc w ∧ Theorem6.Z w = Theorem6.Z x
  by_cases sx : IsSucc x
  · obtain ⟨p, fp, px, zp⟩ := Z_succ sx
    rcases (IsFusible.nonneg fp).eq_or_lt with p0 | p0
    · exfalso
      have z0 : Theorem6.Z p = 1 := by
        rw [← p0]
        show (0:ℚ) + 2 * gapOf 0 = 1
        rw [SE1.gapOf_eq, hmax_zero]
        norm_num
      rw [zp, z0] at zx
      exact lt_irrefl _ zx
    · obtain ⟨w, fw, w₀, nw, zw⟩ := ih ⟨p, fp⟩ px p0 (by rw [← zp]; exact zx)
      exact ⟨w, fw, w₀, nw, zw.trans zp.symm⟩
  · exact ⟨x, fx, x0, sx, rfl⟩

/-- No limit lies strictly inside a run (ENX Cor 2.13: the run points are successors). -/
theorem run_no_limit {w y : ℚ} (fw : IsFusible w) (fy : IsFusible y) (ny : ¬ IsSucc y)
    (h1 : w ≤ y) (h2 : y < Theorem6.Z w) : y = w := by
  have h2' : y < w + 1 / 2 ^ hmax w := by
    have := two_gapOf w
    change y < w + 2 * gapOf w at h2
    linarith
  obtain ⟨j, hj, -⟩ := run_char fw fy h1 h2'
  rcases j with _ | j
  · simpa using hj
  · have s := Theorem6.run_point_succ' fw j
    unfold Splits.sj at s
    rw [← hj] at s
    exact absurd s ny

/-! ## One step of the walk -/

/-- **The landing at a non-run limit is a limit.** From a limit z at precision
`P ≥ h(z) + 1` that is not a run limit, `L = z − b_P` is a limit of height at least P + 1. If L were
a successor, its height would be P (grid parity) and its run would end at `L + b_P = z`. -/
theorem land_limit {z L : ℚ} {P : ℕ} (fz : IsFusible z) (z0 : 0 < z) (ns : ¬ IsSucc z)
    (nr : NonRun z) (hP : hmax z + 1 ≤ P) (hL : z = L + bit P) (L0 : 0 < L) :
    IsFusible L ∧ ¬ IsSucc L ∧ P + 1 ≤ hmax L := by
  have gz : EnxLimit.Grid z P := Splits.gridF fz (by omega)
  have fL : IsFusible L := by
    have h : IsFusible (z - bit P) := limit_sub_grid fz z0 ns gz
    rwa [show z - bit P = L by rw [hL]; ring] at h
  have gz1 : EnxLimit.Grid z (P - 1) := gUp (lim_grid fz z0 ns) (by omega)
  have nsL : ¬ IsSucc L := by
    intro sL
    obtain ⟨p, fp, e, -, hh⟩ := MonP.succ_facts sL
    have ep : L = p + bit (hmax L) := by rw [hh]; exact e
    have gL : EnxLimit.Grid L (hmax L) := fus_grid fL
    have gp : EnxLimit.Grid p (hmax L - 1) := by
      have := fus_grid fp
      rwa [show hmax L - 1 = hmax p by omega]
    rcases lt_trichotomy (hmax L) P with lt | eq | gt
    · exact off_grid (show P - 1 < P by omega) (gUp gL (by omega)) (by rw [← hL]; exact gz1)
    · apply nr L fL L0
      show z = L + 2 * gapOf L
      rw [two_gap_bit, eq]
      exact hL
    · have gLP : EnxLimit.Grid L (hmax L - 1) := by
        have : EnxLimit.Grid (z - bit P) P := gSub gz (gPow P P le_rfl)
        rw [show z - bit P = L by rw [hL]; ring] at this
        exact gUp this (by omega)
      exact off_grid (show hmax L - 1 < hmax L by omega) gp (by rw [← ep]; exact gLP)
  refine ⟨fL, nsL, ?_⟩
  by_contra hc
  push Not at hc
  have gL := gUp (lim_grid fL L0 nsL) (show hmax L - 1 ≤ P - 1 by omega)
  exact off_grid (show P - 1 < P by omega) gL (by rw [← hL]; exact gz1)

/-- One segment landing on a limit: erase `b_P`, continue from L at precision `h(L) + 1`. -/
theorem seg_limit {z L w : ℚ} {P q d : ℕ} (fz : IsFusible z) (z0 : 0 < z) (ns : ¬ IsSucc z)
    (gz : EnxLimit.Grid z P) (fL : IsFusible L) (L1 : 1 ≤ L) (hL : z = L + bit P)
    (tail : Chain L (hmax L + 1) w q d) : Chain z P w q (d + 1) := by
  have h := Chain.seg (u := 0) fz z0 gz le_rfl (fun s => absurd s ns) fL L1
    (by rw [RunWords.sj_zero]; linarith) (by simpa using tail)
  simpa using h

/-- One segment down a run: from `z = Z w` erase `b_P`, land on w's run, continue at precision P + 1. -/
theorem seg_run {z w x : ℚ} {P q d : ℕ} (fz : IsFusible z) (z0 : 0 < z) (ns : ¬ IsSucc z)
    (gz : EnxLimit.Grid z P) (fw : IsFusible w) (w₁ : 1 ≤ w) (hz : z = Theorem6.Z w)
    (hP : hmax w ≤ P) (tail : Chain w (P + 1) x q d) :
    Chain z P x q (d + 1 + (P - hmax w)) := by
  have shape : z - bit P = Splits.sj w (P - hmax w) := by
    rw [Theorem6.sj_bit, show hmax w + (P - hmax w) = P by omega, hz]
  exact Chain.seg fz z0 gz le_rfl (fun s => absurd s ns) fw w₁ shape
    (by rw [show hmax w + (P - hmax w) + 1 + (P - P) = P + 1 by omega]; exact tail)

/-! ## Down the run-limit ladder -/

/-- `run_down`'s statement at one base. -/
def RunDownAt (z : ℚ) : Prop :=
  1 < z → ¬ IsSucc z → ∀ P : ℕ, hmax z + 1 ≤ P →
  ∀ y : ℚ, IsFusible y → ¬ IsSucc y → 1 ≤ y → y < z → EnxLimit.Grid y P →
  ∃ (u : ℚ) (t d : ℕ), Chain z P u (P + t) d ∧ IsFusible u ∧ ¬ IsSucc u ∧ y ≤ u ∧ u ≤ z ∧
    (u = y ∨ NonRun u) ∧ hmax z = hmax u + t ∧ z - u + 2 * bit (hmax z) = 2 * bit (hmax u)

/-- **The run-limit ladder.** From a limit z > 1 at precision `P ≥ h(z) + 1`, toward a
limit y ≥ 1 on grid P below it, the walk runs down `z = Z^t u` one place per rung, to a base u that is
the target or not a run limit; `h(z) = h(u) + t` and `z − u = 2 b_{h(u)} − 2 b_{h(z)}`. -/
theorem run_down {z : ℚ} (fz : IsFusible z) : RunDownAt z := by
  let motive (s : {x : ℚ // IsFusible x}) : Prop := RunDownAt s.1
  suffices all : ∀ s, motive s from all ⟨z, fz⟩
  intro s
  refine WellFounded.induction (C := motive) wellFounded_lt s ?_
  rintro ⟨x, fx⟩ ih
  show RunDownAt x
  intro x1 ns P hP y fy ny y1 yx gy
  by_cases nr : NonRun x
  · exact ⟨x, 0, 0, by simpa using Chain.nil x P, fx, ns, yx.le, le_rfl, Or.inr nr, by simp,
      by ring⟩
  · unfold NonRun at nr
    push Not at nr
    obtain ⟨v, fv, v0, xv⟩ := nr
    obtain ⟨w, fw, w₀, nw, zw⟩ := zbase v fv v0 (by rw [← xv]; exact x1)
    have xw : x = Theorem6.Z w := by rw [zw]; exact xv
    have hx : hmax x = hmax w + 1 := by rw [xw]; exact SE1.lim_full fw w₀ nw
    have xw' : x - w = bit (hmax w) := by
      rw [xw, ← two_gap_bit w]
      show w + 2 * gapOf w - w = 2 * gapOf w
      ring
    have wx : w < x := by linarith [bit_pos (hmax w)]
    have yw : y ≤ w := by
      by_contra h
      push Not at h
      exact absurd (run_no_limit fw fy ny h.le (by rw [← xw]; exact yx)) (ne_of_gt h)
    have w₁ : 1 ≤ w := y1.trans yw
    have gx : EnxLimit.Grid x P := Splits.gridF fx (by omega)
    have x0 : 0 < x := by linarith
    have top : x - w + 2 * bit (hmax x) = 2 * bit (hmax w) := by
      rw [hx, two_bit_succ]; linarith
    rcases yw.lt_or_eq with ylt | heq
    · have IHw : RunDownAt w := ih ⟨w, fw⟩ wx
      obtain ⟨u, t, d, ch, fu, nu, yu, uw, alt, hw, e⟩ :=
        IHw (by linarith) nw (P + 1) (by omega) y fy ny y1 ylt (gUp gy (by omega))
      have ch' := seg_run fx x0 ns gx fw w₁ xw (by omega) ch
      rw [show P + 1 + t = P + (t + 1) by omega] at ch'
      refine ⟨u, t + 1, _, ch', fu, nu, yu, uw.trans wx.le, alt, by omega, ?_⟩
      rw [hx, two_bit_succ]
      linarith
    · exact ⟨w, 1, _, seg_run fx x0 ns gx fw w₁ xw (by omega) (Chain.nil w (P + 1)), fw, nw,
        heq.le, wx.le, Or.inl heq.symm, hx, top⟩

/-! ## The limit descent -/

/-- `descent`'s statement at one base. -/
def DescentAt (z : ℚ) : Prop :=
  1 < z → ¬ IsSucc z → NonRun z → ∀ P : ℕ, hmax z + 1 ≤ P →
  ∀ y : ℚ, IsFusible y → ¬ IsSucc y → 1 ≤ y → y < z → EnxLimit.Grid y P →
  ∀ c : ℕ, bit c ≤ z - y → ∃ q d : ℕ, Chain z P y q d ∧ 2 * P + 2 ≤ q + c ∧ 1 ≤ d

/-- **The limit descent, no hypothesis.** From a non-run limit z > 1 at precision
`P ≥ h(z) + 1` to any limit `y ≥ 1` on grid P with `z − y ≥ b_c`, the chain arrives with precision at
least `2P + 2 − c`, in at least one step. Each landing at a non-run limit gains at least two
(`land_limit`), each run-limit rung one (`run_down`); induction over the fusible numbers. -/
theorem descent {z : ℚ} (fz : IsFusible z) : DescentAt z := by
  let motive (s : {x : ℚ // IsFusible x}) : Prop := DescentAt s.1
  suffices all : ∀ s, motive s from all ⟨z, fz⟩
  intro s
  refine WellFounded.induction (C := motive) wellFounded_lt s ?_
  rintro ⟨z, fz⟩ ih
  show DescentAt z
  intro z1 ns nr P hP y fy ny y1 yz gy c hc
  have z0 : 0 < z := by linarith
  have gz : EnxLimit.Grid z P := Splits.gridF fz (by omega)
  have step : y + 1 / 2 ^ P ≤ z := gStep gy gz yz
  change y + bit P ≤ z at step
  obtain ⟨L, hL⟩ : ∃ L, z = L + bit P := ⟨z - bit P, by ring⟩
  have yL : y ≤ L := by linarith
  have L1 : 1 ≤ L := y1.trans yL
  obtain ⟨fL, nL, hLh⟩ := land_limit fz z0 ns nr hP hL (by linarith)
  have Lz : L < z := by linarith [bit_pos P]
  have gyQ : EnxLimit.Grid y (hmax L + 1) := gUp gy (by omega)
  have far : c < P → bit (c + 1) ≤ L - y := by
    intro cP
    have h1 : bit P ≤ bit (c + 1) := bit_le (by omega)
    have h2 := two_bit_succ c
    linarith
  rcases yL.lt_or_eq with yL' | yeq
  · by_cases nrL : NonRun L
    · -- the landing is not a run limit: induction at L
      have IHL : DescentAt L := ih ⟨L, fL⟩ Lz
      have IH := IHL (by linarith) nL nrL (hmax L + 1) le_rfl y fy ny y1 yL' gyQ
      by_cases cP : c < P
      · obtain ⟨q, d, ch, hq, hd⟩ := IH (c + 1) (far cP)
        exact ⟨q, d + 1, seg_limit fz z0 ns gz fL L1 hL ch, by omega, by omega⟩
      · have gL : EnxLimit.Grid L (hmax L + 1) := Splits.gridF fL (by omega)
        have st : y + 1 / 2 ^ (hmax L + 1) ≤ L := gStep gyQ gL yL'
        change y + bit (hmax L + 1) ≤ L at st
        obtain ⟨q, d, ch, hq, hd⟩ := IH (hmax L + 1) (by linarith)
        exact ⟨q, d + 1, seg_limit fz z0 ns gz fL L1 hL ch, by omega, by omega⟩
    · -- the landing is a run limit: down its ladder first
      obtain ⟨u, t, d1, ch1, fu, nu, yu, uL, alt, hLu, e⟩ :=
        (run_down fL : RunDownAt L) (by linarith) nL (hmax L + 1) le_rfl y fy ny y1 yL' gyQ
      have bL := bit_pos (hmax L)
      rcases yu.lt_or_eq with yu' | uy
      · have nru : NonRun u := by
          rcases alt with h | h
          · exact absurd h (ne_of_gt yu')
          · exact h
        have uz : u < z := lt_of_le_of_lt uL Lz
        have IHu : DescentAt u := ih ⟨u, fu⟩ uz
        have IH := IHu (by linarith) nu nru (hmax L + 1 + t) (by omega) y fy ny y1 yu' (gUp gy (by omega))
        by_cases h3 : c < P ∧ c + 3 ≤ hmax u
        · have f1 := far h3.1
          have b1 : bit (hmax u) ≤ bit (c + 3) := bit_le h3.2
          have b2 := two_bit_succ (c + 2)
          have b3 := two_bit_succ (c + 1)
          obtain ⟨q, d2, ch2, hq, hd⟩ := IH (c + 2) (by linarith)
          exact ⟨q, d1 + d2 + 1, seg_limit fz z0 ns gz fL L1 hL (chain_trans ch1 ch2), by omega,
            by omega⟩
        · have gu : EnxLimit.Grid u (hmax L + 1 + t) := Splits.gridF fu (by omega)
          have st : y + 1 / 2 ^ (hmax L + 1 + t) ≤ u := gStep (gUp gy (by omega)) gu yu'
          change y + bit (hmax L + 1 + t) ≤ u at st
          obtain ⟨q, d2, ch2, hq, hd⟩ := IH (hmax L + 1 + t) (by linarith)
          exact ⟨q, d1 + d2 + 1, seg_limit fz z0 ns gz fL L1 hL (chain_trans ch1 ch2), by omega,
            by omega⟩
      · -- the ladder ends at the target
        rw [← uy] at ch1 e hLu
        refine ⟨hmax L + 1 + t, d1 + 1, seg_limit fz z0 ns gz fL L1 hL ch1, ?_, by omega⟩
        by_cases cP : c < P
        · have f1 := far cP
          have b1 := two_bit_succ (c + 1)
          have hy : hmax y < c + 2 := bit_gt_of_lt (by linarith)
          omega
        · omega
  · -- the landing is the target
    rw [← yeq] at fL nL hLh hL
    have cP : P ≤ c := bit_ge_of_le (by linarith)
    exact ⟨hmax y + 1, 0 + 1, seg_limit fz z0 ns gz fy y1 hL (Chain.nil y (hmax y + 1)), by omega,
      by omega⟩

/-! ## HighRank and FixedWalk -/

/-- **`Leaf_descent.HighRank` from `DispShape`.** With
`Y − Y' = b_c`, `c = ctop − I`, and `h(Y') ≥ c + 1` (DispShape), `run_down` from Y reaches a non-run
base u above Y' at precision K + t with `u − Y' ≥ b_{c+t}`, and `descent` gives precision
`≥ 2K + 2 − c ≥ K + 1 + I` (`ctop ≤ K + 1`, `Leaf_chains.shift_split`). No height law is used. -/
theorem highRank (ds : DispShape) : HighRank := by
  intro k P v X V r n D l H data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1 low
    hs hfl I1 _
  obtain ⟨-, c1⟩ := ds data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl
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
    (run_down fY : RunDownAt Y) Y1 nsY m.K (by omega) Y' fY' ns' Y'1.le Y'Y gY'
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
    obtain ⟨q, d2, ch2, hq, hd⟩ := (descent fu : DescentAt u) (by linarith) nu nru (m.K + t)
      (by omega) Y' fY' ns' Y'1.le yu' (gUp gY' (by omega)) (c + t) far
    obtain ⟨d', n', tr, dd, qq⟩ := chain_walk (chain_trans ch1 ch2) kk (by omega)
    exact ⟨d', n', tr, by omega, by omega⟩
  · exfalso
    rw [← uy] at e
    linarith

/-- **`Leaf_fixedtrace.FixedWalk`, PROVED UNDER `DispShape` alone.** `HighRank` is
`highRank`. -/
theorem fixedWalk_of_shape (ds : DispShape) : Leaf_fixedtrace.FixedWalk :=
  Leaf_descent.fixedWalk_of_disp ds (highRank ds)

/-- `Leaf_limitcell2.FixedTrace` under `DispShape` alone. -/
theorem fixedTrace_of_shape (ds : DispShape) : Leaf_limitcell2.FixedTrace :=
  Leaf_descent.fixedTrace_of_disp ds (highRank ds)

#print axioms off_grid
#print axioms Z_succ
#print axioms zbase
#print axioms run_no_limit
#print axioms land_limit
#print axioms seg_limit
#print axioms seg_run
#print axioms run_down
#print axioms descent
#print axioms highRank
#print axioms fixedWalk_of_shape
#print axioms fixedTrace_of_shape

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rungheight

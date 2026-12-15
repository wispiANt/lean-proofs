module

public import Fusible.LeafChains

@[expose] public section

/-! # `LeafDescent` · the run-limit descent and FixedWalk

`Leaf_twoarmwalk.FixedChain` asked for a chain from the visited base Y to the new projection Y' by
segment counting. `Leaf_chains` showed one segment is not enough. This module replaces the
counting by the **run-limit ladder** over Y':

* `ladder y j`: `z 0 = y`, `z (j+1) = Z (z j)`, where `Z w = w + 2·gap(w)` is the run limit
  (`Theorem6.Z`). Over a limit y, every rung is again a limit of height exactly one more
  (`SE1.runlim_ns`, `SE1.lim_full`), so `z j = y + 2 b_h − 2 b_{h+j}` with `h = hmax y`, and
  `Y = y + 2 b_h` is the ladder's limit (`top_not_succ`: Y is not a successor).
* `ladder_chain`: one rung down is one segment "erase `b_P` at the current precision P, run
  `P − h − j` column moves", and it gains exactly one place. Induction over the rungs gives
  `Chain (z j) P y (P + j)`. This is the descent invariant: precision = start + number of limit
  landings so far.
* `ladder_descent` (no hypothesis): from `Y = y + 2 b_h` at precision K, erasing `b_K` lands on
  the rung `z (K+1−h)` at precision K+2 (rank two: "a two-limit midpoint gains at least two"), and
  the ladder brings it down to y at precision `2K + 3 − h`.
* `limit_visit` (no hypothesis): from a limit, the first step gains one place and the walk then
  visits any base on the visit's grid below the landing (`grid_visit_trace`).

`fixedWalk_of_disp` proves `Leaf_fixedtrace.FixedWalk` from these lemmas, the named arithmetic
input `DispShape` (the fixed-lag displacement `Y − Y' = b_{ctop−I}` with `h(Y') ≥ ctop − I + 1`) and
the named walk input `HighRank` (only the rank ≥ 3 case `h(Y') ≥ ctop − I + 2`). Y and Y' being
limits is proved (`mid_limit`). The count `K + 1 + I` comes from `Leaf_chains.shift_split`. Nothing is restated: chains are `Leaf_twoarmwalk.Chain`,
ladders use `Theorem6.Z`, states `CWDouble.Mid`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_descent
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le)
open ColumnWalkCore (State Visit roof refAt k0 baseOf)
open CWDouble (Mid Cond)
open Leaf_onemove (clx)
open Leaf_limitcell2 (XLowered)
open Leaf_twoarmwalk (Chain chain_walk)
open Leaf_chains (ctop)
noncomputable section

/-! ## The run-limit ladder -/

/-- The run-limit ladder over y: `z 0 = y`, `z (j+1) = Z (z j)` (the limit of z j's run). -/
def ladder (y : ℚ) : ℕ → ℚ
  | 0 => y
  | j+1 => Theorem6.Z (ladder y j)

theorem two_gap_bit (x : ℚ) : 2 * gapOf x = bit (hmax x) := Splits.two_gap x

theorem two_bit_succ (n : ℕ) : 2 * bit (n + 1) = bit n := by
  unfold bit; rw [pow_succ]; field_simp

/-- **The ladder over a limit.** Every rung is a fusible limit, its height is
`hmax y + j` (`SE1.lim_full`), and `z j + 2 b_{h+j} = y + 2 b_h`. -/
theorem ladder_facts {y : ℚ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y) :
    ∀ j, IsFusible (ladder y j) ∧ 0 < ladder y j ∧ ¬ IsSucc (ladder y j) ∧
      hmax (ladder y j) = hmax y + j ∧ ladder y j + 2 * bit (hmax y + j) = y + 2 * bit (hmax y)
  | 0 => ⟨fy, y0, ns, by simp [ladder], by simp [ladder]⟩
  | j+1 => by
    obtain ⟨f, p, n, h, e⟩ := ladder_facts fy y0 ns j
    have r := SE1.runlim_ns f
    have hl := SE1.lim_full f p n
    have hz : 2 * gapOf (ladder y j) = bit (hmax y + j) := by rw [two_gap_bit, h]
    have hb : 2 * bit (hmax y + (j+1)) = bit (hmax y + j) := two_bit_succ _
    have eq : ladder y (j+1) = ladder y j + 2 * gapOf (ladder y j) := rfl
    refine ⟨by rw [eq]; exact r.1, by rw [eq]; exact r.2.1, by rw [eq]; exact r.2.2, ?_, ?_⟩
    · rw [eq, hl, h]; omega
    · rw [eq]; linarith

theorem ladder_ge {y : ℚ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y) (j : ℕ) :
    y ≤ ladder y j := by
  obtain ⟨-, -, -, -, e⟩ := ladder_facts fy y0 ns j
  have := bit_le (Nat.le_add_right (hmax y) j)
  linarith

/-- **The ladder's limit is not a successor.** If `Y = y + 2 b_h` were `p + gap p`, a rung would
fall strictly inside `(p, p + gap p)`, against `FusibleNumber.gap`. -/
theorem top_not_succ {y Y : ℚ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y)
    (hY : Y = y + 2 * bit (hmax y)) : ¬ IsSucc Y := by
  rintro ⟨p, fp, hp⟩
  obtain ⟨fj, -, -, -, ej⟩ := ladder_facts fy y0 ns (hmax p + 3)
  have h1 : (2:ℚ) ^ (hmax p + 1) * 2 < 2 ^ (hmax y + (hmax p + 3)) := by
    rw [← pow_succ]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have key : 2 * bit (hmax y + (hmax p + 3)) < bit (hmax p + 1) := by
    unfold bit
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have gp : gapOf p = bit (hmax p + 1) := rfl
  have bp := bit_pos (hmax y + (hmax p + 3))
  refine FusibleNumber.gap fp _ fj ⟨?_, ?_⟩
  · linarith
  · change _ < p + gapOf p
    linarith

/-- **One rung down is one segment, and gains one place.** From rung j at any precision
`P ≥ hmax y + j`, the chain reaches y at precision `P + j` in at least j steps. Each segment erases
`b_P` (rung j+1 is a limit on grid P) and lands on the run of rung j at `P − h − j`, which runs
down to rung j at precision P + 1. -/
theorem ladder_chain {y : ℚ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y) (one : 1 ≤ y) :
    ∀ j P, hmax y + j ≤ P → ∃ d, Chain (ladder y j) P y (P + j) d ∧ j ≤ d
  | 0, P, _ => ⟨0, by simpa [ladder] using Chain.nil y P, le_rfl⟩
  | j+1, P, hP => by
    obtain ⟨fj, -, -, hj, -⟩ := ladder_facts fy y0 ns j
    obtain ⟨fj1, pj1, nj1, hj1, -⟩ := ladder_facts fy y0 ns (j+1)
    obtain ⟨d, ch, hd⟩ := ladder_chain fy y0 ns one j (P+1) (by omega)
    have u_eq : hmax (ladder y j) + (P - (hmax y + j)) = P := by omega
    have shape : ladder y (j+1) - bit P = Splits.sj (ladder y j) (P - (hmax y + j)) := by
      show Theorem6.Z (ladder y j) - bit P = _
      rw [Theorem6.sj_bit, u_eq]
    have grid : EnxLimit.Grid (ladder y (j+1)) P := Splits.gridF fj1 (by omega)
    have onej : 1 ≤ ladder y j := one.trans (ladder_ge fy y0 ns j)
    have ch' : Chain (ladder y j) (hmax (ladder y j) + (P - (hmax y + j)) + 1 + (P - P)) y
        (P + 1 + j) d := by
      rw [show hmax (ladder y j) + (P - (hmax y + j)) + 1 + (P - P) = P + 1 by omega]; exact ch
    have seg := Chain.seg fj1 pj1 grid le_rfl (fun s => absurd s nj1) fj onej shape ch'
    exact ⟨_, by rwa [show P + 1 + j = P + (j+1) by omega] at seg, by omega⟩

/-- **The run-limit descent, no hypothesis.** Let y ≥ 1 be a
limit of height h and `Y = y + 2 b_h` the limit of its ladder, read at precision K with
`h ≤ K + 1`. Erasing `b_K` lands on rung `K + 1 − h` at precision K + 2, and the ladder brings it
down to y: precision `2K + 3 − h` in at least `K + 2 − h` steps. -/
theorem ladder_descent {y Y : ℚ} {K : ℕ} (fy : IsFusible y) (y0 : 0 < y) (ns : ¬ IsSucc y)
    (one : 1 ≤ y) (fY : IsFusible Y) (hY : Y = y + 2 * bit (hmax y))
    (gY : EnxLimit.Grid Y K) (hK : hmax y ≤ K + 1) :
    ∃ d, Chain Y K y (2 * K + 3 - hmax y) d ∧ K + 2 - hmax y ≤ d := by
  set k := K + 1 - hmax y with hk
  obtain ⟨fk, -, -, hhk, ek⟩ := ladder_facts fy y0 ns k
  have bK : 2 * bit (hmax y + k) = bit K := by
    rw [show hmax y + k = K + 1 by omega]; exact two_bit_succ K
  have shape : Y - bit K = Splits.sj (ladder y k) 0 := by
    rw [RunWords.sj_zero]; linarith
  have Y0 : 0 < Y := by have := bit_pos (hmax y); linarith
  have onek : 1 ≤ ladder y k := one.trans (ladder_ge fy y0 ns k)
  obtain ⟨d, ch, hd⟩ := ladder_chain fy y0 ns one k (K + 2) (by omega)
  have ch' : Chain (ladder y k) (hmax (ladder y k) + 0 + 1 + (K - K)) y
      (2 * K + 3 - hmax y) d := by
    rw [show hmax (ladder y k) + 0 + 1 + (K - K) = K + 2 by omega,
      show 2 * K + 3 - hmax y = K + 2 + k by omega]; exact ch
  have seg := Chain.seg fY Y0 gY le_rfl (fun s => absurd s (top_not_succ fy y0 ns hY)) fk onek
    shape ch'
  exact ⟨_, seg, by omega⟩

/-- **A limit's first step gains one place, then the walk visits the grid below (no hypothesis).**
From the cell over a limit Y at precision M, the limit move lands on `Y − b_M` at precision above
M (`Leaf_walkapi.limit_move`); `grid_visit_trace` then reaches any base W ≥ 1 below the landing on
a grid at most M + 1, keeping precision. -/
theorem limit_visit {Y W : ℚ} {kk g : ℕ} (fY : IsFusible Y) (Y1 : 1 ≤ Y) (ns : ¬ IsSucc Y)
    (fW : IsFusible W) (W₁ : 1 ≤ W) (le : W ≤ Y - bit (hmax Y + 1 + kk))
    (gW : EnxLimit.Grid W g) (hg : g ≤ hmax Y + 1 + kk + 1) :
    ∃ d n', CellTrace 2 (cellR Y kk) d (cellR W n') ∧
      hmax Y + 1 + kk + 1 ≤ hmax W + 1 + n' ∧ 1 ≤ d := by
  obtain ⟨fL, hT, hL⟩ := Leaf_walkapi.limit_move fY (by linarith) ns kk
  obtain ⟨d, m, t, hm, -⟩ := grid_visit_trace fW fL (by linarith) le 0 g gW (by omega)
  refine ⟨d + 1, m, ?_, by omega, by omega⟩
  have c2 : (2:ℚ) ≤ cellR Y kk := by linarith [Leaf_twoarmwalk.cell_ge Y kk]
  have t2 : CellTrace 2 (T (cellR Y kk)) d (cellR W m) := by
    rw [hT]; exact t.lower (by linarith)
  exact CellTrace.step c2 t2

/-! ## The projections (from `S3Project.Projection`) -/

/-- The projection of a walk state is a fusible base above 1 (`S3Project.Projection`: the core is
at least its stage-b base, which is at least 1, and N lies above the core). -/
theorem proj_base {P v x y R : ℚ} {gx gy c : ℕ} (m : Mid P v x y gx gy c R) :
    IsFusible ((m.cA.core + m.N) / 2) ∧ 1 < (m.cA.core + m.N) / 2 := by
  have hp := m.proj
  unfold S3Project.Projection S3Project.Lag S3Project.First at hp
  obtain ⟨lag, first, -, ble, -, fY, -⟩ := hp
  have b1 : 1 ≤ (baseOf m.cB).val := (baseOf m.cB).property.2
  have a1 : 1 ≤ m.cA.core := by
    rcases Nat.eq_zero_or_pos m.s with h0 | hpos
    · simp only [h0, Function.iterate_zero, id_eq] at ble; linarith
    · have := lag.2 0 hpos
      simp only [Function.iterate_zero, id_eq] at this; linarith
  exact ⟨fY, by linarith [first.1]⟩

/-- The first witness of a walk state lies below P (as `Leaf_jointthreeshifts.N_le` for `State`). -/
theorem mid_N_le {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {x y R : ℚ} {gx gy c : ℕ} (m : Mid P v x y gx gy c R) : m.N ≤ P := by
  obtain ⟨⟨lt, -⟩, -, -, bx, hN, -⟩ := m.proj
  have p1 : (1:ℚ) ≤ 2 ^ m.s := one_le_pow₀ (by norm_num)
  have nn : (0:ℚ) ≤ (baseOf m.cB).val + 1 - T^[m.s] m.cA.core := by linarith
  have q : ((baseOf m.cB).val + 1 - T^[m.s] m.cA.core) / 2 ^ m.s ≤
      (baseOf m.cB).val + 1 - T^[m.s] m.cA.core := div_le_self nn p1
  have := Leaf_jointthreeshifts.core_le_stage m.cA
  have := m.cA.stage_le
  have := data.cut
  linarith

/-- **A fixed limit mate gives a limit midpoint, for every walk state.** Both cores are
limits (`CeilingCore.limit`), so `S3Link.limit_midpoint` applies. -/
theorem mid_limit {P v X V r : ℚ} {n D l H : ℕ} (data : Integration.Local P v X V r n D l H)
    {x y R : ℚ} {gx gy c : ℕ} (m : Mid P v x y gx gy c R) : ¬ IsSucc ((m.cA.core + m.N) / 2) :=
  (S3Link.limit_midpoint data.ih m.cA.limit.1 m.proj (mid_N_le data m) m.cB.limit).2.2

/-! ## FixedWalk -/

/-- FixedWalk's binders, with a conclusion `C` about Y (the visited base), Y' (the new projection)
and the state pair: the common shape of `DispShape` and `HighRank`. -/
def AtShift {k : ℕ} (C : ∀ {P v x y : ℚ} {gy : ℕ} {R R1 : ℚ}, Mid P v x y k gy (k+1) R →
    Mid P v x y (k+1) gy (k+1) R1 → ℚ → ℕ → Prop) : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ} (m : Mid P v x y k gy (k+1) R), m.d0 = 0 →
  ∀ {Y : ℚ} {kk : ℕ}, R = cellR Y kk → (m.cA.core + m.N) / 2 = Y → m.K = hmax Y + 1 + kk →
    m.jx = 0 → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∀ {R1 : ℚ} (m1 : Mid P v x y (k+1) gy (k+1) R1), XLowered m m1 →
    m1.s = m.s → (m1.flip = m.flip ∨ m.s = 0) → C m m1 Y kk

/-- **Named input `DispShape`.** Binders exactly those of
`Leaf_fixedtrace.FixedWalk`; `Y' = (m1.cA.core + m1.N)/2`, `I = m1.jx`. The fixed-lag
displacement: Y drops by the single bit `b_{ctop − I}` (the moved bit `b_{ctop}`,
`Leaf_chains.shift_bit`, plus the new run's `b_{h'+1} − b_{h'+I+1}` halved), and for
I ≥ 1 the midpoint Y' is at least that deep (`ctop − I + 1 ≤ h(Y')`: the fixed mate only adds
height), with `I ≤ ctop` ("I ≤ m_A"). Pure arithmetic on the projections. -/
def DispShape : Prop := ∀ {k : ℕ}, AtShift (k := k) fun m m1 Y _ =>
  (m1.jx = 0 → Y - (m1.cA.core + m1.N) / 2 = bit (ctop m)) ∧
  (1 ≤ m1.jx → Y - (m1.cA.core + m1.N) / 2 = bit (ctop m - m1.jx) ∧
    ctop m - m1.jx + 1 ≤ hmax ((m1.cA.core + m1.N) / 2) ∧ m1.jx ≤ ctop m)

/-- **Named input `HighRank`: FixedWalk where Y lies rank ≥ 3 above Y'.**
FixedWalk's conclusion, asked only when I ≥ 1 and `h(Y') ≥ ctop − I + 2`, i.e. `Y = Y' + 2^r b_{h(Y')}`
with r ≥ 2 (a mate of rank ≥ 2, a crossing, or a smaller-side move). The case `h(Y') = ctop − I + 1`
(Y the ladder limit over Y') is proved here (`ladder_descent`). -/
def HighRank : Prop := ∀ {k : ℕ}, AtShift (k := k) fun m m1 Y kk =>
  1 ≤ m1.jx → ctop m - m1.jx + 2 ≤ hmax ((m1.cA.core + m1.N) / 2) →
  ∃ (d kk' : ℕ), CellTrace 2 (cellR Y kk) d (cellR ((m1.cA.core + m1.N) / 2) kk') ∧
    m.K + 1 + m1.jx ≤ hmax ((m1.cA.core + m1.N) / 2) + 1 + kk' ∧ 1 ≤ d

/-- **`Leaf_fixedtrace.FixedWalk`, PROVED UNDER `DispShape` and `HighRank`.** I = 0: `limit_visit`
(Y is a limit by `mid_limit`; Y' is on grid K below the landing since ctop ≤ K by `shift_split`).
I ≥ 1 and `h(Y') = ctop − I + 1`: Y is the ladder limit over Y' (`Y − Y' = b_{h−1} = 2 b_h`) and
`ladder_descent` through `chain_walk` gives `2K + 3 − h(Y') ≥ K + 1 + I`, because
`h(Y') + I = ctop + 1 ≤ K + 2` (`shift_split`). I ≥ 1 and `h(Y') ≥ ctop − I + 2`: `HighRank`. -/
theorem fixedWalk_of_disp (ds : DispShape) (hr : HighRank) : Leaf_fixedtrace.FixedWalk := by
  intro P v X V r n D l H k data hk kl x y arms dx gy hgy R m d0 Y kk hR hY hK j0 cond R1 m1
    low hs hfl
  obtain ⟨c0, c1⟩ := ds data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl
  have high := hr data hk kl arms dx hgy m d0 hR hY hK j0 cond m1 low hs hfl
  beta_reduce at high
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
    · exact high I1 (by omega)
    · -- the ladder case: h(Y') = ctop − I + 1, so Y − Y' = b_{h−1} = 2 b_h
      have hh : hmax Y' = ctop m - m1.jx + 1 := by omega
      have top : Y = Y' + 2 * bit (hmax Y') := by
        rw [hh, two_bit_succ]; linarith
      have cK : ctop m ≤ m.K + 1 := by rcases split with h | ⟨h, -⟩ <;> omega
      obtain ⟨d, ch, hd⟩ := ladder_descent fY' (by linarith) ns' Y'1.le fY top gY (by omega)
      obtain ⟨d', n', t, dd, qq⟩ := chain_walk ch kk (by omega)
      exact ⟨d', n', t, by omega, by omega⟩

/-- `Leaf_limitcell2.FixedTrace` under `DispShape` and `HighRank` (the run clause is
`Leaf_fixedtrace`'s). -/
theorem fixedTrace_of_disp (ds : DispShape) (hr : HighRank) : Leaf_limitcell2.FixedTrace :=
  Leaf_fixedtrace.fixedTrace (fixedWalk_of_disp ds hr)

#print axioms two_bit_succ
#print axioms ladder_facts
#print axioms ladder_ge
#print axioms top_not_succ
#print axioms ladder_chain
#print axioms ladder_descent
#print axioms limit_visit
#print axioms proj_base
#print axioms mid_N_le
#print axioms mid_limit
#print axioms fixedWalk_of_disp
#print axioms fixedTrace_of_disp

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_descent

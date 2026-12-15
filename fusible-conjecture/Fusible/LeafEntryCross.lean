-- `LeafEntryCross`: EntryCross proved.
module

public import Fusible.LeafHighPrice

@[expose] public section

/-!
`Leaf_highprice.EntryCross` is the walk geometry for y from at or above 7/4: for a
comparison with 3/2 ≤ a < 7/4 ≤ b and y precision below j = N−p, one of the payment visit,
the entry walk (`EntryApproach`), the common block, or the different-block walk
(`DiffApproach`). It is proved here with no hypothesis.

* **y′.** y′ = y − b_{e′} is a pure cell 𝒞(b′,n′) with b′ ≥ 7/4, or y is the translate on 7/4
  and y′ the translate on L₀ = 3/2 (`y_shape`).
* **The y′ walk**. From 𝒞(b′,n′) the walk visits 𝒞(7/4,n) ("it cannot skip 7/4",
  grid visit at grid 2), one limit step later the translate on L_m with m = K−2 = n+5
  (h(7/4) = 6), and then every lower gate L_μ, μ ≤ m (grid visit at grid μ+2) (`walk74`,
  `walk_L`, `gate_walk`).
* **The y walk** follows by the comparison's `Lead` (stopped synchronization): it visits each
  gate at a higher index, and lands one step after 7/4 on a translate L_M with M ≥ m+1.
* **x′** is classified by `Leaf_middlewalk.drop` into four shapes. A block ≥ m gives the entry
  numbers (`entry_reduce`, the reduction to block m by the gate recurrence).
  A block < m gives the different-block walk to L_{i+1} and the gate gain of y
  (`diff_approach`). The identical translate and the translates on limits are
  paid by y's visits. The two leftover ties are excluded by (15) directly. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrycross
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_le bit_lt)
open Integration (Comparison)
open StoppedSync (Counted)
open PriceLaws (gateH blockA blockB L blockBase gateH_succ)
open L_middle (Paid SameBlock)
open Leaf_highprice (EntryCross EntryApproach DiffApproach)
noncomputable section

/-! ### 7/4 and the gates -/

/-- 7/4 = 2 − b₂ is occupied, of height 6 (digit law, one deficit bit). -/
theorem seven_data : IsFusible (7/4 : ℚ) ∧ hmax (7/4 : ℚ) = 6 := by
  have word : Theorem6.Digits [2] := ⟨List.pairwise_singleton _ _, by simp⟩
  have data := Theorem6.level_one_height word
  have pt : Theorem6.Point 1 [2] = (7/4 : ℚ) := by
    simp only [Theorem6.Point, Theorem6.value, List.map, List.sum_cons, List.sum_nil]
    norm_num [bit]
  have f := data.1.mpr (by simp)
  have hh := data.2.2 f
  rw [pt] at f hh
  refine ⟨f, ?_⟩
  rw [hh]; simp [Theorem6.endBit]

theorem seven_not_succ : ¬ IsSucc (7/4 : ℚ) :=
  Leaf_highprice.not_succ_of_grid (Leaf_middlewalk.g74 2 le_rfl) (by rw [seven_data.2]; norm_num)

theorem L_grid (μ : ℕ) : EnxLimit.Grid (L μ) (μ + 2) := by
  unfold L
  exact gSub (Leaf_middlewalk.g74 (μ+2) (by omega)) (gPow (μ+2) (μ+2) le_rfl)

theorem L_one (μ : ℕ) : (1 : ℚ) ≤ L μ := by
  have q : bit (μ + 2) ≤ 1/4 := by
    have := bit_le (show 2 ≤ μ + 2 by omega); norm_num [bit] at this ⊢; linarith
  unfold L
  linarith

theorem L_lt {μ ν : ℕ} (h : μ < ν) : L μ < L ν := by
  unfold L; linarith [bit_lt (show μ + 2 < ν + 2 by omega)]

/-- The limit step from 𝒞(7/4, n) lands on the translate on L_{n+5}. -/
theorem landing74 (n : ℕ) : T (cellR (7/4 : ℚ) n) = cellR (L (n+5)) 0 := by
  rw [StoppedSync.landing seven_data.1 n, seven_data.2]
  unfold L
  rw [show 6 + n + 1 = n + 5 + 2 by omega]

/-! ### The y′ walk -/

/-- y′ is a pure cell over b′ ≥ 7/4, or y is the translate on 7/4 and y′ the translate on L₀. -/
theorem y_shape {b : ℚ} {k e : ℕ} (fb : IsFusible b) (hb : 7/4 ≤ b)
    (g : LeastGrid (cellR b k) e) (e1 : 1 ≤ e) :
    (∃ (b' : ℚ) (n' : ℕ), cellR b k - bit e = cellR b' n' ∧ IsFusible b' ∧ 7/4 ≤ b') ∨
    (b = 7/4 ∧ k = 0 ∧ cellR b k - bit e = cellR (L 0) 0) := by
  cases k with
  | succ k0 =>
    left
    have he := Leaf_middlewalk.lg_unique g (StrictCharts.positive_depth fb k0)
    refine ⟨b, k0, ?_, fb, hb⟩
    rw [he, show hmax b + 1 + (k0 + 1) = hmax b + 1 + k0 + 1 by omega, ReferenceBit.cell_width]
    ring
  | zero =>
    have gb := StrictCharts.translate_depth.mp g
    have shift : ∀ c : ℚ, cellR c 0 = c + 1 := fun c => Theorem6.edge_zero c
    have e0 : cellR b 0 - bit e = cellR (b - bit e) 0 := by rw [shift, shift]; ring
    have cap : e ≤ hmax b := le_of_not_gt fun lt => gb.2 _ lt (Splits.gridF fb le_rfl)
    obtain ⟨-, -, fa, -⟩ := counted_cell_erasure fb (by linarith) 0 e gb.1 (by omega)
      (fun _ => gb.2)
    rcases hb.eq_or_lt with h74 | lt
    · subst h74
      right
      have l2 : LeastGrid (7/4 : ℚ) 2 := by
        have := Leaf_middlewalk.lsb (x := 2) (a := 0) (b := 2) ⟨2, by norm_num⟩ (by norm_num)
        rwa [show (2:ℚ) - bit 2 = 7/4 by norm_num [bit]] at this
      have e2 := Leaf_middlewalk.lg_unique gb l2
      refine ⟨rfl, rfl, ?_⟩
      rw [e0, e2]; rfl
    · left
      refine ⟨b - bit e, 0, e0, fa, ?_⟩
      rcases Nat.lt_or_ge e 2 with e1' | e2
      · have he : e = 1 := by omega
        subst he
        have g32 : EnxLimit.Grid (3/2 : ℚ) 1 := ⟨3, by norm_num⟩
        have s1 := gStep g32 gb.1 (by linarith)
        have g2 : EnxLimit.Grid (2 : ℚ) 1 := ⟨4, by norm_num⟩
        have ne : (2:ℚ) ≠ b := by
          rintro rfl
          exact gb.2 0 (by norm_num) ⟨2, by norm_num⟩
        have two : (2:ℚ) ≤ b := by norm_num at s1; linarith
        have s2 := gStep g2 gb.1 (lt_of_le_of_ne two ne)
        norm_num [bit] at s2 ⊢; linarith
      · have s := gStep (Leaf_middlewalk.g74 e e2) gb.1 lt
        have : bit e = 1 / 2^e := rfl
        linarith

/-- The y′ walk reaches 7/4 (it cannot skip it: 7/4 is on grid 2). -/
theorem walk74 {b' : ℚ} (fb : IsFusible b') (hb : 7/4 ≤ b') (n' : ℕ) :
    ∃ n s c, Counted (7/4) n b' n' s c := by
  have h4 := Leaf_highprice.four_le_hmax fb (by linarith)
  obtain ⟨d, m, path, -, -⟩ := grid_visit_trace seven_data.1 fb (by norm_num) hb n' 2
    (Leaf_middlewalk.g74 2 le_rfl) (by omega)
  obtain ⟨c, w⟩ := StoppedSync.count_trace fb seven_data.1 (by norm_num)
    (path.lower (by norm_num))
  exact ⟨m, d, c, w⟩

/-- One limit step after 𝒞(7/4, n): the translate on L_m, m = K−2 = n+5. -/
theorem walk_L {b' : ℚ} {n' n s c : ℕ} (w : Counted (7/4) n b' n' s c) :
    Counted (L (n+5)) 0 b' n' (s+1) (c+1) := by
  have eL : (7/4 : ℚ) - bit (hmax (7/4 : ℚ) + n + 1) = L (n+5) := by
    rw [seven_data.2]; unfold L; rw [show 6 + n + 1 = n + 5 + 2 by omega]
  have tail : Counted (L (n+5)) 0 ((7/4 : ℚ) - bit (hmax (7/4 : ℚ) + n + 1)) 0 0 0 := by
    rw [eL]; exact .stop (PriceLaws.L_data _).1 (L_one _)
  have lo : (1 : ℚ) ≤ (7/4 : ℚ) - bit (hmax (7/4 : ℚ) + n + 1) := by rw [eL]; exact L_one _
  exact w.append (.lim seven_data.1 seven_not_succ lo tail)

/-- From the translate on L_m the walk visits every lower gate (grid visit at grid μ+2). -/
theorem gate_down {μ m : ℕ} (lt : μ < m) : ∃ nμ s c, Counted (L μ) nμ (L m) 0 s c := by
  obtain ⟨fμ, -⟩ := PriceLaws.L_data μ
  obtain ⟨fm, hm⟩ := PriceLaws.L_data m
  obtain ⟨d, k, path, -, -⟩ := grid_visit_trace fμ fm (by linarith [L_one μ]) (L_lt lt).le 0
    (μ+2) (L_grid μ) (by rw [hm]; omega)
  obtain ⟨c, w⟩ := StoppedSync.count_trace fm fμ (L_one μ) (path.lower (by linarith [L_one μ]))
  exact ⟨k, d, c, w⟩

/-- The y′ walk visits every gate L_μ, μ ≤ m = n+5 ("all subsequent lower gates are visited in
order"). -/
theorem gate_walk {b' : ℚ} {n' n s c : ℕ} (w : Counted (7/4) n b' n' s c) {μ : ℕ}
    (hμ : μ ≤ n + 5) : ∃ nμ sμ cμ, Counted (L μ) nμ b' n' sμ cμ := by
  rcases hμ.lt_or_eq with lt | rfl
  · obtain ⟨nμ, s', c', v⟩ := gate_down lt
    exact ⟨nμ, _, _, (walk_L w).append v⟩
  · exact ⟨0, _, _, walk_L w⟩

/-! ### Prices -/

theorem price_ge (i J T n : ℕ) :
    gateH i (2 * (J:ℤ) + T + 6 + n) ≤ Leaf_middlewalk.price i J T n := by
  unfold Leaf_middlewalk.price
  have h1 : (0:ℤ) ≤ (J:ℤ) * ((2 * (J:ℤ) + T + 6 + n) - J - 4) :=
    mul_nonneg (by positivity) (by omega)
  have h2 : (0:ℤ) ≤ T := by positivity
  linarith

theorem price_zero (i n : ℕ) : Leaf_middlewalk.price i 0 0 n = gateH i (6 + n) := by
  unfold Leaf_middlewalk.price; simp

theorem gate_step (m : ℕ) {z : ℤ} (hz : 1 ≤ z) : gateH m z + 1 ≤ gateH m (z + 1) := by
  have hA := Leaf_middlewalk.blockA_one m
  have hB := L_middle.blockB_ge m
  have e : gateH m (z + 1) - gateH m z = 2 * (blockA m * z) + blockA m + blockB m := by
    unfold gateH; ring
  have hz' := mul_le_mul_of_nonneg_left hz (by linarith : (0:ℤ) ≤ blockA m)
  rw [mul_one] at hz'
  linarith

theorem le_two_pow (d : ℕ) : (d : ℤ) + 1 ≤ 2 ^ d := by
  induction d with
  | zero => norm_num
  | succ n ih => push_cast; rw [pow_succ]; linarith

/-- **Reduction to block m**: an x′ of price (16) in block β ≥ m, other than the
translate on L_m, costs at least H_m(P₁) with P₁ ≥ 7 and j ≤ P₁+m+2. -/
theorem entry_reduce {m β J T n0 : ℕ} {hx' : ℤ} {j : ℕ} (hβ : m ≤ β)
    (h7 : β = m → 1 ≤ 2 * J + T + n0) (px : hx' = Leaf_middlewalk.price β J T n0)
    (hj : j ≤ 2 * J + T + 6 + n0 + β + 1) :
    ∃ P1 : ℤ, 7 ≤ P1 ∧ gateH m P1 ≤ hx' ∧ (j : ℤ) ≤ P1 + m + 2 := by
  have pg : gateH β (2 * (J:ℤ) + T + 6 + n0) ≤ hx' := by rw [px]; exact price_ge β J T n0
  obtain ⟨d, rfl⟩ : ∃ d, β = m + d := ⟨β - m, by omega⟩
  rcases Nat.eq_zero_or_pos d with rfl | dpos
  · have := h7 rfl
    rw [Nat.add_zero] at pg
    exact ⟨2 * (J:ℤ) + T + 6 + n0, by omega, pg, by omega⟩
  · obtain ⟨r0, -⟩ := Leaf_middlewalk.rec_split m d (2 * (J:ℤ) + T + 6 + n0) (by omega)
    have pw := le_two_pow d
    have Q6 : (6:ℤ) ≤ 2 * (J:ℤ) + T + 6 + n0 := by omega
    have hd : (1:ℤ) ≤ d := by exact_mod_cast dpos
    have hjz : (j:ℤ) ≤ 2 * (J:ℤ) + T + 6 + n0 + m + d + 1 := by omega
    have prod := mul_nonneg (show (0:ℤ) ≤ 2^d - 1 by linarith)
      (show (0:ℤ) ≤ 2 * (J:ℤ) + T + 6 + n0 - 6 by linarith)
    refine ⟨2 ^ d * (2 * (J:ℤ) + T + 6 + n0), by nlinarith, by linarith, ?_⟩
    nlinarith

theorem approach_of {y' : ℚ} {hx' : ℤ} {j m : ℕ}
    (start : y' = cellR (L m) 0 ∨ ∃ (b' : ℚ) (n' n s c : ℕ), y' = cellR b' n' ∧
      Counted (7/4) n b' n' s c ∧ m + 2 = hmax (7/4 : ℚ) + 1 + n)
    (h : ∃ P1 : ℤ, 7 ≤ P1 ∧ gateH m P1 ≤ hx' ∧ (j : ℤ) ≤ P1 + m + 2) :
    EntryApproach y' hx' (j : ℤ) := by
  obtain ⟨P1, h7, hx, hj⟩ := h
  exact ⟨m, P1, h7, hx, hj, start⟩

/-! ### Payment and the different-block walk -/

/-- Payment (9) at a visit of the y walk. -/
theorem paid_visit {P F r a b : ℚ} {N p q i k : ℕ} (c : Comparison P F r a b N p q i k)
    {y0 : ℚ} {t k0 B : ℕ} (fy0 : IsFusible y0) (path : CellTrace 2 (cellR b k) t (cellR y0 k0))
    (at0 : (a < y0 ∧ B = hmax y0 + 1 + k0) ∨ (a = y0 ∧ LeastGrid (cellR y0 k0) B))
    (jB : N - p ≤ B) : Paid r a N p := by
  obtain ⟨-, -, wr⟩ := c.lr
  have pq := c.time
  have qN := c.positive
  exact ⟨y0, q + t, k0, B, fy0, wr.to_trace.append (path.lower (by norm_num)), at0, jB,
    by omega⟩

/-- **The different-block walk**: the y′ walk to 𝒞(L_{α+1}, n) and y's visit there
at a higher index give `DiffApproach`, with y's gain H_α(2(n+6)+2) − H_α(2(n+6)) from the gate
recurrence. -/
theorem diff_approach {P y y' b' : ℚ} {α n' nμ s cc : ℕ} {hx' hx : ℤ} {j Jx Tx nx : ℕ}
    {δ lift : ℤ} (ih : IH P) (fy : IsFusible y) (yP : y < P) (fy' : IsFusible y')
    (yP' : y' < P) (ey : y' = cellR b' n') (w : Counted (L (α+1)) nμ b' n' s cc)
    (vis : ∃ t jj, CellTrace 2 y t (cellR (L (α+1)) jj) ∧ s + cc ≤ t ∧ nμ + 1 ≤ jj)
    (X : Leaf_middlewalk.XProf hx' hx j α Jx Tx nx δ lift) :
    DiffApproach y' hx' hx (hmax y) (j : ℤ) := by
  obtain ⟨d01, l01, px, ix, j0, j1⟩ := X
  obtain ⟨t, jj, path, clock, lead⟩ := vis
  have full := w.trace.lower (by norm_num : (1:ℚ) ≤ 2)
  rw [← ey] at full
  obtain ⟨-, lt', hp'⟩ := CellTrace.price_below ih fy' yP' full
  obtain ⟨-, lt, hp⟩ := CellTrace.price_below ih fy yP (path.lower (by norm_num))
  have g1 := Leaf_highprice.price_gate ih (α+1) nμ lt'
  have g2 := Leaf_highprice.price_gate ih (α+1) jj lt
  have mono := Leaf_middlewalk.gate_mono (α+1) (z := 6 + ((nμ + 1 : ℕ) : ℤ)) (w := 6 + (jj : ℤ))
    (by omega) (by omega)
  have r1 := gateH_succ α (6 + ((nμ + 1 : ℕ) : ℤ))
  have r0 := gateH_succ α (6 + (nμ : ℤ))
  have a1 : (2:ℤ) * (6 + ((nμ + 1 : ℕ) : ℤ)) = 2 * ((nμ : ℤ) + 6) + 2 := by push_cast; ring
  have a0 : (2:ℤ) * (6 + (nμ : ℤ)) = 2 * ((nμ : ℤ) + 6) := by ring
  rw [a1] at r1
  rw [a0] at r0
  have hpz : (hmax y : ℤ) = t + hmax (cellR (L (α+1)) jj) := by exact_mod_cast hp
  have hpz' : (hmax y' : ℤ) = s + hmax (cellR (L (α+1)) nμ) := by exact_mod_cast hp'
  have clk : (s : ℤ) ≤ t := by exact_mod_cast (show s ≤ t by omega)
  have sq : (0:ℤ) ≤ (6 + ((nμ + 1 : ℕ) : ℤ) - 2) ^ 2 - (6 + (nμ : ℤ) - 2) ^ 2 := by
    have h0 : (0:ℤ) ≤ nμ := by positivity
    push_cast; nlinarith
  refine ⟨α, Jx, Tx, nμ, s, cc, b', n', 2 * (Jx:ℤ) + Tx + 6 + nx, δ, lift, d01, l01, px, ix,
    by omega, ?_, ey, w, ?_⟩
  · rcases d01 with rfl | rfl
    · have := j0 rfl; omega
    · have := j1 rfl; omega
  · linarith

/-! ### EntryCross -/

set_option maxHeartbeats 4000000 in
/-- **EntryCross, proved**. -/
theorem entryCross_proved : EntryCross := by
  refine ⟨fun {P F r a b N p q i k} c fr ab al au bl yj => ?_⟩
  obtain ⟨fa, -, wf⟩ := c.lf
  obtain ⟨fb, -, wr⟩ := c.lr
  obtain ⟨-, gx⟩ := StrictCharts.lag_grid c.lf c.gf
  obtain ⟨-, gy⟩ := StrictCharts.lag_grid c.lr c.gr
  have xP : cellR a i < P := (Leaf_middlewalk.trace_le wf.to_trace le_rfl).trans_lt c.fp
  obtain ⟨fy, yP, -⟩ := CellTrace.price_below c.ih fr c.rp wr.to_trace
  obtain ⟨fy', yP'⟩ := Leaf_highwalk.shifted_cell c.lr c.gr c.rp c.positive
  have pq := c.time
  have qN := c.positive
  have first := c.first
  have second := c.second
  have hb4 := Leaf_highprice.four_le_hmax fb (by linarith)
  obtain ⟨i₁, J₁, T₁, rfl⟩ := Leaf_middlewalk.classify fa al au
  have X := Leaf_middlewalk.drop c.ih i₁ J₁ T₁ i (N-p) rfl gx xP
  rcases y_shape fb bl gy (by omega) with ⟨b', n', ey, fb', hb'⟩ | ⟨rfl, rfl, ey⟩
  swap
  · -- y is the translate on 7/4, y′ the translate on L₀ (m = 0): every x′ gives the entry numbers.
    rw [seven_data.2] at yj
    right; left
    rcases X with ⟨m', rfl, hj, h', -⟩ | ⟨t, rfl, rfl, hj, h', -⟩ |
      ⟨J0, rfl, rfl, rfl, hj, h', -⟩ | ⟨rfl, rfl, rfl, hG, h4⟩
    · exact approach_of (m := 0) (Or.inl ey)
        (entry_reduce (Nat.zero_le _) (fun _ => by omega) h' (by omega))
    · exact approach_of (m := 0) (Or.inl ey)
        (entry_reduce (Nat.zero_le _) (fun _ => by omega) h' (by omega))
    · exact approach_of (m := 0) (Or.inl ey)
        (entry_reduce (Nat.zero_le _) (fun _ => by omega) h' (by omega))
    · rcases i₁ with _ | i0
      · omega
      · obtain ⟨hj, h', -⟩ := h4 i0 rfl
        exact approach_of (m := 0) (Or.inl ey)
          (entry_reduce (Nat.zero_le _) (fun _ => by omega) h' (by omega))
  -- y′ = 𝒞(b′,n′), b′ ≥ 7/4: the walk through 7/4 (K = n+7) to L_m, m = n+5.
  have b'1 : (1:ℚ) ≤ b' := by linarith
  obtain ⟨n, s, cc, w⟩ := walk74 fb' hb' n'
  have wL := walk_L w
  have start : cellR b k - bit (N-q) = cellR (L (n+5)) 0 ∨
      ∃ (b'' : ℚ) (n'' n0 s0 c0 : ℕ), cellR b k - bit (N-q) = cellR b'' n'' ∧
        Counted (7/4) n0 b'' n'' s0 c0 ∧ n + 5 + 2 = hmax (7/4 : ℚ) + 1 + n0 :=
    Or.inr ⟨b', n', n, s, cc, ey, w, by rw [seven_data.2]; omega⟩
  -- the y walk follows at a higher index (stopped synchronization, the comparison's Lead)
  have visit : ∀ {z : ℚ} {nz sz cz : ℕ}, IsFusible z → 1 ≤ z → Counted z nz b' n' sz cz →
      ∃ t jj, CellTrace 2 (cellR b k) t (cellR z jj) ∧ sz + cz ≤ t ∧ nz + 1 ≤ jj :=
    fun fz z1 v => c.lead b' _ n' _ _ _ fb' b'1 fz z1 ey v
  have gates : ∀ μ, μ ≤ n + 5 → ∃ nμ sμ cμ, Counted (L μ) nμ b' n' sμ cμ :=
    fun μ h => gate_walk w h
  -- y lands one step after 7/4 on the translate on L_M, M ≥ m+1
  obtain ⟨M, tM, hM, pathM⟩ :
      ∃ M t, n + 6 ≤ M ∧ CellTrace 2 (cellR b k) t (cellR (L M) 0) := by
    obtain ⟨t, jj, path, -, hj⟩ := visit seven_data.1 (by norm_num) w
    refine ⟨jj + 5, t + 1, by omega, ?_⟩
    have one := CellTrace.step (floor := 2) (x := cellR (7/4 : ℚ) jj)
      (by linarith [(ReferenceBit.cell_bounds (7/4 : ℚ) jj).1])
      (CellTrace.nil (T (cellR (7/4 : ℚ) jj)))
    rw [landing74] at one
    exact path.append one
  rcases X with ⟨m', rfl, hj, h', h⟩ | ⟨t, rfl, rfl, hj, h', h⟩ |
    ⟨J0, rfl, rfl, rfl, hj, h', h⟩ | ⟨rfl, rfl, rfl, hG, h4⟩
  · -- x = 𝒞(S^T B_{iJ}, m'+1), x′ = 𝒞(S^T B_{iJ}, m')
    rcases Nat.lt_or_ge i₁ (n+5) with lt | ge
    · right; right; right
      obtain ⟨nμ, sμ, cμ, v⟩ := gates (i₁+1) (by omega)
      exact diff_approach c.ih fy yP fy' yP' ey v (visit (PriceLaws.L_data _).1 (L_one _) v)
        (Leaf_middlewalk.x1_prof i₁ J₁ T₁ m' hj h' h)
    · by_cases same : i₁ = n + 5 ∧ J₁ = 0 ∧ T₁ = 0 ∧ m' = 0
      · -- x = 𝒞(L_m, 1): y visits L_m at positive index
        obtain ⟨rfl, rfl, rfl, rfl⟩ := same
        left
        obtain ⟨t, jj, path, -, hjj⟩ := visit (PriceLaws.L_data _).1 (L_one _) wL
        obtain ⟨jj0, rfl⟩ : ∃ jj0, jj = jj0 + 1 := ⟨jj - 1, by omega⟩
        have hA : Theorem6.S^[0] (blockBase (n+5) 0) = L (n+5) := by
          simp [PriceLaws.blockBase_zero]
        refine paid_visit c (PriceLaws.L_data _).1 path
          (.inr ⟨hA, StrictCharts.positive_depth (PriceLaws.L_data _).1 jj0⟩) ?_
        rw [(PriceLaws.L_data _).2]; omega
      · right; left
        exact approach_of start (entry_reduce ge (fun _ => by omega) h' (by omega))
  · -- x translated on S^{t+1} B_{iJ}, x′ on S^t B_{iJ}
    rcases Nat.lt_or_ge i₁ (n+5) with lt | ge
    · right; right; right
      obtain ⟨nμ, sμ, cμ, v⟩ := gates (i₁+1) (by omega)
      exact diff_approach c.ih fy yP fy' yP' ey v (visit (PriceLaws.L_data _).1 (L_one _) v)
        (Leaf_middlewalk.x2_prof i₁ J₁ t hj h' h)
    · by_cases same : i₁ = n + 5 ∧ J₁ = 0 ∧ t = 0
      · -- x′ is the translate on L_m and x its successor translate: (15) fails at y's visit
        exfalso
        obtain ⟨rfl, rfl, rfl⟩ := same
        obtain ⟨tt, jj, path, clock, hjj⟩ := visit (PriceLaws.L_data _).1 (L_one _) wL
        have full := wL.trace.lower (by norm_num : (1:ℚ) ≤ 2)
        rw [← ey] at full
        obtain ⟨-, lt', hp'⟩ := CellTrace.price_below c.ih fy' yP' full
        obtain ⟨-, lt, hp⟩ := CellTrace.price_below c.ih fy yP (path.lower (by norm_num))
        have g0 := Leaf_highprice.price_gate0 c.ih (n+5) lt'
        have g1 := Leaf_highprice.price_gate c.ih (n+5) jj lt
        have mono := Leaf_middlewalk.gate_mono (n+5) (z := 7) (w := 6 + (jj : ℤ))
          (by norm_num) (by omega)
        have hx1 : Leaf_middlewalk.price (n+5) 0 (0+1) 0 = gateH (n+5) 7 + 1 := by
          unfold Leaf_middlewalk.price; norm_num
        rw [Leaf_middlewalk.price_L] at h'
        rw [hx1] at h
        zify at second hp hp' clock
        have ccz : (0:ℤ) ≤ cc := by positivity
        linarith
      · right; left
        exact approach_of start (entry_reduce ge (fun _ => by omega) h' (by omega))
  · -- x translated on B_{i,J0+1}, x′ on B_{i,J0}
    rcases Nat.lt_or_ge i₁ (n+5) with lt | ge
    · by_cases small : J0 ≤ 3
      · -- y visits L_{i+1} with precision ≥ j
        left
        obtain ⟨nμ, sμ, cμ, v⟩ := gates (i₁+1) (by omega)
        obtain ⟨t, jj, path, -, hjj⟩ := visit (PriceLaws.L_data _).1 (L_one _) v
        have alt := (PriceLaws.block_bases i₁ (J0+1) 0).2.2.2
        refine paid_visit c (PriceLaws.L_data _).1 path (.inl ⟨alt, rfl⟩) ?_
        rw [(PriceLaws.L_data _).2]; omega
      · -- the lift to the pure cells on L_{i+1}
        obtain ⟨u, rfl⟩ : ∃ u, J0 = u + 3 := ⟨J0 - 3, by omega⟩
        have XP := Leaf_middlewalk.x3_lift i₁ u (by omega) h' h
        rcases Nat.lt_or_ge (i₁+1) (n+5) with lt2 | ge2
        · right; right; right
          obtain ⟨nμ, sμ, cμ, v⟩ := gates (i₁+1+1) (by omega)
          exact diff_approach c.ih fy yP fy' yP' ey v
            (visit (PriceLaws.L_data _).1 (L_one _) v) XP
        · have hm : i₁ + 1 = n + 5 := by omega
          obtain ⟨-, -, px, -, -, -⟩ := XP
          rw [hm, price_zero] at px
          rcases Nat.lt_or_ge u 2 with u1 | u2
          · -- u = 1: the lifted x′ is one short of H_m(7); (15) fails outright
            exfalso
            obtain ⟨s', s2', py⟩ := Leaf_highprice.entry_price c.ih fy' yP' start
            have hA := L_middle.blockA_ge (n+5)
            have hB := L_middle.blockB_ge (n+5)
            have d76 : gateH (n+5) 7 - gateH (n+5) 6 = 13 * blockA (n+5) + blockB (n+5) := by
              unfold gateH; ring
            rcases Nat.lt_or_ge u 1 with u0 | u1'
            · omega
            have hu : u = 1 := by omega
            subst hu
            have e7 : (6:ℤ) + ((1:ℕ):ℤ) = 7 := by norm_num
            rw [e7] at px
            zify at first
            have qp : (q:ℤ) - p ≤ n + 11 := by omega
            have hY : ((n+5 : ℕ) : ℤ) = (n:ℤ) + 5 := by push_cast; ring
            have k1 : 13 * blockA (n+5) + blockB (n+5) ≤ (s':ℤ) + n + 13 := by linarith
            have k2 : 12 * blockA (n+5) ≤ (s':ℤ) + n + 13 := by linarith
            have k3 := sq_nonneg ((n+5 : ℕ) : ℤ)
            have k4 : (0:ℤ) ≤ n := by positivity
            linarith
          · right; left
            refine approach_of start ⟨(u:ℤ) + 5, by omega, ?_, by omega⟩
            have st := gate_step (n+5) (z := (u:ℤ) + 5) (by omega)
            have e : (u:ℤ) + 5 + 1 = 6 + u := by ring
            rw [e] at st
            linarith
    · by_cases same : i₁ = n + 5 ∧ J0 = 0
      · -- x′ is the translate on L_m, x on B_{m,1}: y lands on L_M above a
        obtain ⟨rfl, rfl⟩ := same
        left
        have alt := (PriceLaws.block_bases (n+5) (0+1) 0).2.2.2
        have mono := Leaf_middlewalk.L_mono (show n + 5 + 1 ≤ M by omega)
        exact paid_visit c (PriceLaws.L_data M).1 pathM (.inl ⟨by linarith, rfl⟩)
          (by rw [(PriceLaws.L_data M).2]; omega)
      · right; left
        exact approach_of start (entry_reduce ge (fun _ => by omega) h' (by omega))
  · -- x translated on L_{i0+1}, x′ on L_{i0}
    rcases i₁ with _ | i0
    · omega
    obtain ⟨hj, h', -⟩ := h4 i0 rfl
    have hA : Theorem6.S^[0] (blockBase (i0+1) 0) = L (i0+1) := by
      simp [PriceLaws.blockBase_zero]
    rcases lt_trichotomy i0 (n+5) with lt | rfl | gt
    · -- y visits L_{i0+1} = a at positive index
      left
      obtain ⟨nμ, sμ, cμ, v⟩ := gates (i0+1) (by omega)
      obtain ⟨t, jj, path, -, hjj⟩ := visit (PriceLaws.L_data _).1 (L_one _) v
      obtain ⟨jj0, rfl⟩ : ∃ jj0, jj = jj0 + 1 := ⟨jj - 1, by omega⟩
      exact paid_visit c (PriceLaws.L_data _).1 path
        (.inr ⟨hA, StrictCharts.positive_depth (PriceLaws.L_data _).1 jj0⟩)
        (by rw [(PriceLaws.L_data _).2]; omega)
    · -- x′ is the translate on L_m, x on L_{m+1}: y lands on L_M, M ≥ m+1
      left
      rcases hM.eq_or_lt with hM' | hM'
      · subst hM'
        have d := Leaf_middlewalk.depth_L (n+5)
        rw [hA] at d
        have lg := StrictCharts.translate_depth.mpr d
        exact paid_visit c (PriceLaws.L_data _).1 pathM (.inr ⟨hA, lg⟩) (by omega)
      · exact paid_visit c (PriceLaws.L_data M).1 pathM
          (.inl ⟨by rw [hA]; exact L_lt (by omega), rfl⟩)
          (by rw [(PriceLaws.L_data M).2]; omega)
    · right; left
      exact approach_of start (entry_reduce gt.le (fun _ => by omega) h' (by omega))

/-- EntryWalk, hence the Middle slot, with no hypothesis left. -/
theorem entryWalk_closed : Leaf_middlewalk.EntryWalk :=
  Leaf_highprice.entryWalk_proved entryCross_proved

theorem middle_closed : L_middle.MiddleR :=
  Leaf_highprice.middle_of_cross entryCross_proved

#print axioms seven_data
#print axioms y_shape
#print axioms walk74
#print axioms walk_L
#print axioms gate_walk
#print axioms entry_reduce
#print axioms diff_approach
#print axioms entryCross_proved
#print axioms entryWalk_closed
#print axioms middle_closed

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_entrycross

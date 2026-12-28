module

public import FixedProof.Corner.CalcRowD
public import FixedProof.Corner.CalcRaiseB
public import FixedProof.Corner.CalcTE
public import FixedProof.Corner.CalcChordC
public import FixedProof.Corner.CalcRowQ

@[expose] public section

/-! `row_facts` of the interface `IfCalc` (Lemma 11 (a), (c), (d), (e) with Lemma 10 (c)), put together from the calculus modules:
`row_basic` for (a), (d), `row_T_abs` and `chord_gen` for (e), `raise_gen` for (c). New here is only the bound for `𝒬` of the section
with the last label (`Rw.qv`), from `Rw.J_main`. `rw_ev3` is `rw_ev'` of `CalcRaiseB` with the larger window `W3`. -/
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false
open Finset
namespace Corner
set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- every row of the window comes with all the estimates of `Rw` and `RwB` -/
theorem rw_ev3 (r : ℕ) : ∃ K K₂ M C B : ℝ, 1 ≤ K ∧ 1 ≤ K₂ ∧ 1 ≤ M ∧ 1 ≤ C ∧ 1 ≤ B ∧ Ev r fun P =>
    2 * M * P.h ≤ 1 ∧ B * P.et ≤ 1 ∧ 3 * P.et ≤ 1 ∧ 1 ≤ P.et * P.w ∧ (∀ m D', W3 P m D' → WF K P m D') ∧
    (∀ m D' y, WF K P m D' → |y - P.x m| ≤ 5 * P.et * P.t → Nb M P m D' y) ∧ ∀ s D u v z l, P.Row s D u v z l → Rw K K₂ M C P s D u v z l ∧ RwB B P s D u v z l := by
  obtain ⟨C₀, K, E, hC₀, hK, hE, HF⟩ := fac_ev r
  obtain ⟨K₂, hK₂, HP⟩ := pro_cmp K hK
  obtain ⟨M, hM, HN⟩ := nb_all K hK
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hC : 1 ≤ 2 * K + K ^ 2 + 8 * r * K := by nlinarith
  obtain ⟨B, hB, HB⟩ := rowB r K K₂ M (2 * K + K ^ 2 + 8 * r * K) hK hK₂ hM hC
  refine ⟨K, K₂, M, 2 * K + K ^ 2 + 8 * r * K, B, hK, hK₂, hM, hC, hB, ?_⟩
  set δ := 1 / (200 * C₀ * K * K₂ * M * B) with hδ
  have p : 0 < 200 * C₀ * K * K₂ * M * B := by positivity
  have δ0 : 0 < δ := by positivity
  refine (HF δ δ0).imp fun P F => ?_
  have e0 := F.B.t0; have ed := F.B.ed; have h0 := F.B.h0; have he := F.B.h_e
  have one : ∀ X : ℝ, 1 ≤ X → X ≤ 200 * C₀ * K * K₂ * M * B → X * P.et ≤ 1 := fun X h1 h2 => by
    calc X * P.et ≤ (200 * C₀ * K * K₂ * M * B) * δ := mul_le_mul h2 ed e0.le p.le
      _ = 1 := by rw [hδ]; field_simp
  have b1 : 1 ≤ C₀ * K := one_le_mul_of_one_le_of_one_le hC₀ hK
  have b2 : 1 ≤ C₀ * K * K₂ := one_le_mul_of_one_le_of_one_le b1 hK₂
  have b3 : 1 ≤ C₀ * K * K₂ * M := one_le_mul_of_one_le_of_one_le b2 hM
  have b4 : 1 ≤ C₀ * K * K₂ * M * B := one_le_mul_of_one_le_of_one_le b3 hB
  have le1 : ∀ a b : ℝ, 1 ≤ a → 0 ≤ b → b ≤ a * b := fun a b ha hb => le_mul_of_one_le_left hb ha
  have hM2 : 2 * M * P.et ≤ 1 := one _ (by linarith) (by
    have : M ≤ C₀ * K * K₂ * M := by
      calc M = 1 * M := (one_mul M).symm
        _ ≤ C₀ * K * K₂ * M := by gcongr
    nlinarith)
  have hMe : M * P.et ≤ 1 := by nlinarith
  have hBe : B * P.et ≤ 1 := one _ hB (by
    have : B ≤ C₀ * K * K₂ * M * B := le1 _ _ b3 (by linarith)
    nlinarith)
  have hKe : K₂ * (K * P.et) ≤ 1 := by
    rw [← mul_assoc]
    exact one _ (one_le_mul_of_one_le_of_one_le hK₂ hK) (by
      have : K₂ * K ≤ C₀ * K * K₂ := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ C₀ * K * K₂) (by linarith : (0:ℝ) ≤ M)) (by linarith : (0:ℝ) ≤ B)])
  have hδ1 : 200 * C₀ * K * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one p]
    have : 200 * C₀ * K * 1 ≤ 200 * C₀ * K * (K₂ * M * B) := by
      gcongr; nlinarith [one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK₂ hM) hB]
    linarith
  have lo := (rank_small F hδ1).1
  have eb := F.eb (by
    rw [hδ, div_le_div_iff₀ p (by norm_num)]; nlinarith)
  have ew : 1 ≤ P.et * P.w := by nlinarith [F.B.tw]
  have e3 : 3 * P.et ≤ 1 := one 3 (by norm_num) (by linarith)
  refine ⟨by nlinarith, hBe, e3, ew, fun m D' hw' => F.wf hw', fun m D' y wfm hy => HN r P m D' y wfm hMe hy,
    fun s D u v z l row => ?_⟩
  obtain ⟨w3, w3'⟩ := row.win.w3 (K := K) e0.le ew
  have wf := F.wf w3
  have hz : |z - P.x s| ≤ 3 * P.et * P.t := row.rz.trans (by nlinarith)
  have hzl : |z - l - P.x s| ≤ 3 * P.et * P.t := row.rl.trans (by nlinarith)
  have topv : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → v j = 0 := fun j hj =>
    le_antisymm ((row.vu j).trans (row.top j hj).le) ((row.u0 _).trans (row.uv j))
  have pu : Pro K K₂ P s D u z := ⟨wf, lo, hKe, hz, row.u0, row.u1, row.top, row.hz.symm⟩
  have pv : Pro K K₂ P s D v (z - l) := ⟨wf, lo, hKe, hzl, fun j => (row.u0 _).trans (row.uv j),
    fun j => (row.vu j).trans (row.u1 j), topv, row.hl.symm⟩
  obtain ⟨c1, c2, c3, c4⟩ := HP r P s D u z pu
  obtain ⟨d1, d2, d3, d4⟩ := HP r P s D v (z - l) pv
  have R : Rw K K₂ M (2 * K + K ^ 2 + 8 * r * K) P s D u v z l :=
    ⟨row, pu, pv, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩, HN r P s D z wf hMe (hz.trans (by have : 0 ≤ P.et * P.t := mul_nonneg e0.le (Nat.cast_nonneg _); linarith)),
      fun y hy => wf.rqf le_rfl hy⟩
  exact ⟨R, HB P s D u v z l R hBe⟩

variable {r : ℕ} {K K₂ M C B : ℝ} {P : Dat r} {s : ℕ} {D z l : ℝ} {u v : ℕ → ℝ}

/-- moving the lattice changes its first moment about `z` by `O(w W)` per unit -/
theorem WF.lat_move (wf : WF K P s D) (nb : Nb M P s D z) (hM : 2 * M * P.h ≤ 1) (hz : |z - P.x s| ≤ 3 * P.et * P.t) {y y' : ℝ}
    (h0 : z - 2 ≤ y) (h1 : y ≤ y') (h2 : y' ≤ z) :
    |lat P.t (fun x => P.W s D x * (x - z)) y' - lat P.t (fun x => P.W s D x * (x - z)) y| ≤ 20 * P.w * (y' - y) * P.W s D z := by
  have et := wf.et0; have eb := wf.eb
  have hz6 : |z - P.x s| ≤ 6 * P.et * P.t := hz.trans (by linarith)
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have W0 := nb.pos
  have t1 : (3:ℝ) ≤ P.t := P.t3'
  have tw := wf.tw
  have zz := wf.zt (z := z - 3 * (P.et * P.t)) (by
    have := abs_le.1 hz; rw [abs_le]; constructor <;> linarith)
  have hp : ∀ i ∈ range (P.t + 1), 0 ≤ y - i := fun i hi => by
    have : (i:ℝ) ≤ P.t := by exact_mod_cast Nat.le_of_lt_succ (mem_range.1 hi)
    linarith
  have key : ∀ i ∈ range (P.t + 1), |P.W s D (y' - i) * (y' - i - z) - P.W s D (y - i) * (y - i - z)| ≤
      (P.t + 2) * (P.W s D (y' - i) - P.W s D (y - i)) + (y' - y) * P.W s D z := fun i hi => by
    have hi0 := hp i hi
    have hit : (i:ℝ) ≤ P.t := by exact_mod_cast Nat.le_of_lt_succ (mem_range.1 hi)
    have hi1 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have m1 := wf.mono_low hi0 (show y - i ≤ y' - i by linarith) (by linarith) hz6
    have m2 := wf.mono_low hi0 (show y - i ≤ z by linarith) le_rfl hz6
    have p := (wf.Wpos hi0 (by have := (abs_le.1 hz6).2; linarith)).le
    have e : P.W s D (y' - i) * (y' - i - z) - P.W s D (y - i) * (y - i - z) =
        (P.W s D (y' - i) - P.W s D (y - i)) * (y' - i - z) + P.W s D (y - i) * (y' - y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg (mul_nonneg p (by linarith)), mul_comm]
      exact mul_le_mul_of_nonneg_left m2 (by linarith)
  have sl := (abs_le.1 (nb.slope (y := y) (y' := y') (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith))).2
  rw [abs_of_nonneg (by linarith : 0 ≤ y' - y)] at sl
  have yy : 0 ≤ y' - y := by linarith
  have sl2 : P.F s D y' - P.F s D y ≤ 2 * (y' - y) * P.W s D z := by
    have : M * P.h * P.W s D z * (y' - y) ≤ 1 / 2 * P.W s D z * (y' - y) := by gcongr; linarith
    have : 0 ≤ (y' - y) * P.W s D z := by positivity
    linarith
  rw [lat, lat, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  change (P.t + 2) * (P.F s D y' - P.F s D y) + _ ≤ _
  have a1 := mul_le_mul_of_nonneg_left sl2 (show (0:ℝ) ≤ P.t + 2 by linarith)
  have q : 0 ≤ (y' - y) * P.W s D z := by positivity
  have a2 := mul_le_mul_of_nonneg_right (show 3 * (P.t:ℝ) + 5 ≤ 20 * P.w by linarith) q
  push_cast
  linarith

/-- `𝒬` of the section with the last label is `O(w (|1 - l| + τ) W)` -/
theorem Rw.qv (hK : 1 ≤ K) (hK₂ : 1 ≤ K₂) (hC : 1 ≤ C) (hB : 1 ≤ B) (R : Rw K K₂ M C P s D u v z l) (RB : RwB B P s D u v z l)
    (hM : 2 * M * P.h ≤ 1) (l2 : l ≤ 2) :
    P.Qp s D v (z - l) ≤ (B + (K₂ * (C + 40 * r * K + 4 * K + 8 * K ^ 2) * B + 10 * r * B + 16) + 30) * P.w * (|1 - l| + P.ts) * P.W s D z := by
  have J := R.J_main hK hK₂ hC hB RB
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = K₂ * (C + 40 * r * K + 4 * K + 8 * K ^ 2) * B + 10 * r * B + 16 := ⟨_, rfl⟩
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have A20 : 0 ≤ A2 := by rw [hA2]; positivity
  rw [← hA2] at J ⊢
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have et0 := wf.et0
  have hz := R.pu.hz
  have l0 := RB.l0
  have W0 := R.nb.pos
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  set f : ℝ → ℝ := fun x => P.W s D x * (x - z) with hf
  -- the identity
  have la : ∀ c, lat P.t f c = lat P.t (fun y => P.W s D y * y) c - z * P.F s D c := fun c => by
    change _ = lat P.t _ c - z * lat P.t (P.W s D) c
    rw [lat, lat, lat, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [hf]; ring
  have id1 : P.Qu s D v (z - l) = P.Qu s D u z - P.Jr s D u v z + (lat P.t f z - lat P.t f (z - l)) := by
    have e : P.Jr s D u v z = (∑ j ∈ range (s + 1), P.W s D j * u j * j - z * ∑ j ∈ range (s + 1), P.W s D j * u j) -
        (∑ j ∈ range (s + 1), P.W s D j * v j * j - z * ∑ j ∈ range (s + 1), P.W s D j * v j) := by
      rw [Dat.Jr, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← R.row.hz, ← R.row.hl, la, la, Dat.Qu, Dat.Qu]; ring
  -- one step of the lattice
  have st : lat P.t f z - lat P.t f (z - 1) = (P.t + 1) * P.W s D (z - (P.t + 1 : ℕ)) := by
    have e2 : ∀ i : ℕ, f (z - 1 - i) = f (z - (i + 1 : ℕ)) := fun i => by congr 1; push_cast; ring
    rw [lat, lat, sum_congr rfl fun i _ => e2 i, ← sum_sub_distrib]
    have := sum_range_sub' (fun i : ℕ => f (z - i)) (P.t + 1)
    rw [this, hf]; push_cast; ring
  obtain ⟨T0, T1⟩ := wf.tail_W (hz.trans (by linarith))
  have ta : P.ta s D z = P.ts * P.W s D z := rfl
  have ta' : P.ta s D (z - l) = P.ts * P.W s D (z - l) := rfl
  have w1 := sm.w1; have tw := wf.tw
  have st' : lat P.t f z - lat P.t f (z - 1) ≤ 2 * P.w * (P.ts * P.W s D z) := by
    rw [st, ← ta]; exact mul_le_mul (by linarith) T1 T0.le (by linarith)
  -- from `z - 1` to `z - l`
  have mv : lat P.t f (z - 1) - lat P.t f (z - l) ≤ 20 * P.w * |1 - l| * P.W s D z := by
    rcases le_total l 1 with h | h
    · have a := wf.lat_move R.nb hM hz (y := z - 1) (y' := z - l) (by linarith) (by linarith) (by linarith)
      have := (abs_le.1 a).1
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - l)]
      have e : z - l - (z - 1) = 1 - l := by ring
      rw [e] at this; linarith
    · have a := wf.lat_move R.nb hM hz (y := z - l) (y' := z - 1) (by linarith) (by linarith) (by linarith)
      have := (abs_le.1 a).2
      rw [abs_of_nonpos (by linarith : 1 - l ≤ 0)]
      have e : z - 1 - (z - l) = -(1 - l) := by ring
      rw [e] at this; exact this
  have Wl : P.W s D (z - l) ≤ 2 * P.W s D z := by
    have a := (abs_le.1 (R.nb.W3 (z - l) (by rw [abs_le]; constructor <;> linarith))).2
    have : M * P.h * P.W s D z ≤ 1 / 2 * P.W s D z := by gcongr; linarith
    linarith
  have q1 := RB.q1; have q0 := RB.q0
  obtain ⟨lm0, lm1⟩ := wf.lmb
  have lm2 : P.lm ≤ 1 := lm1.trans (by have := wf.small; have : 0 < K * P.h := by positivity
                                       linarith)
  set ee := |1 - l| with hee
  have ee0 : 0 ≤ ee := abs_nonneg _
  have J1 := (abs_le.1 J).1
  have eQ : P.Qu s D u z = P.Qp s D u z - 2 * P.w * P.ta s D z := by rw [Dat.Qp]; ring
  have j2 : -(2 * P.w * P.ta s D z) ≤ P.lm * P.Qu s D u z := by
    have a : 0 ≤ P.lm * P.Qp s D u z := mul_nonneg lm0.le q0
    have ta0 : 0 ≤ 2 * P.w * P.ta s D z := by rw [ta]; positivity
    have b : P.lm * (2 * P.w * P.ta s D z) ≤ 1 * (2 * P.w * P.ta s D z) := mul_le_mul_of_nonneg_right lm2 ta0
    rw [eQ]; linarith
  have eh : P.et * P.h ≤ 1 := by
    have := mul_le_mul sm.e2 sm.h1 h0.le (by norm_num); linarith
  have j3 : A2 * (P.et * P.h * (P.w * ee) + P.w * P.ts) * P.W s D z ≤ A2 * (1 * (P.w * ee) + P.w * P.ts) * P.W s D z := by gcongr
  have p1 : 0 ≤ P.w * ee * P.W s D z := by positivity
  have p2 : 0 ≤ P.w * P.ts * P.W s D z := by positivity
  have p3 : 2 * P.w * P.ta s D (z - l) ≤ 4 * (P.w * P.ts * P.W s D z) := by
    rw [ta']
    calc _ ≤ 2 * P.w * (P.ts * (2 * P.W s D z)) := by gcongr
      _ = _ := by ring
  rw [Dat.Qp, id1]
  rw [ta] at j2 eQ
  linarith

set_option maxHeartbeats 2000000 in
theorem row_facts (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D u v z l, P.Row s D u v z l →
    0 ≤ l ∧ l ≤ 1 + C * P.chi ∧
    -- (d): the radius is close to an integer
    (∃ k : ℤ, |z - k| ≤ C * (P.w * |1 - l| + P.chi)) ∧
    -- (e) with 10(c)
    (∀ X, P.RowX s D u v X → |X - z - (1 - l) * P.H s D z| ≤ C * P.h * min l |1 - l| + C * P.chi) ∧
    -- (c) for both sections
    (∀ D', D ≤ D' → D' ≤ D + P.h →
      (∃ z', |z' - z| ≤ C * (D' - D) * |1 - l| + C * P.chi ∧ P.F s D' z' = ∑ j ∈ range (s + 1), P.W s D' j * u j) ∧
      (∃ y', |y' - (z - l)| ≤ C * (D' - D) * |1 - l| + C * P.chi ∧
        P.F s D' y' = ∑ j ∈ range (s + 1), P.W s D' j * v j)) ∧
    -- (d): if the radius is close to `K` then few `K`-sets are missing
    (∀ (K : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 4 → |z - K| ≤ δ →
      1 - u K ≤ C * (P.w * |1 - l| + δ + P.chi) ∧ (1 ≤ K → 1 - v (K - 1) ≤ C * (P.w * |1 - l| + δ + P.chi))) := by
  obtain ⟨C₁, hC₁, H1⟩ := row_basic r
  obtain ⟨C₂, hC₂, H2⟩ := row_T_abs r
  obtain ⟨C₃, hC₃, H3⟩ := chord_gen r
  obtain ⟨K, K₂, M, C, B, hK, hK₂, hM, hC, hB, H⟩ := rw_ev3 r
  obtain ⟨A, hA, HR⟩ := raise_gen r K K₂ M hK hK₂
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨G, hG⟩ : ∃ G, G = B + (K₂ * (C + 40 * r * K + 4 * K + 8 * K ^ 2) * B + 10 * r * B + 16) + 30 := ⟨_, rfl⟩
  have BG : B ≤ G := by
    have : 0 ≤ K₂ * (C + 40 * r * K + 4 * K + 8 * K ^ 2) * B + 10 * r * B + 16 := by positivity
    linarith
  have G1 : 1 ≤ G := hB.trans BG
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = 8 * K₂ * A * G := ⟨_, rfl⟩
  have A₂0 : 0 < A₂ := by rw [hA₂]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = C₁ + C₂ + 2 * C₃ + A₂ + 100 := ⟨_, rfl⟩
  have pS : 0 < 100 * (S + A) := by rw [hS]; positivity
  refine ⟨S, by linarith, (((H1.and H2).and H3).and (H.and (ev_et r (δ := 1 / (100 * (S + A))) (by positivity)))).imp
    fun P ⟨⟨⟨H1, H2⟩, H3⟩, ⟨hM2, hBe, e3, ew, HWF, HNb, H⟩, ⟨_, _, _, eδ, _, _⟩⟩ => fun s D u v z l row => ?_⟩
  obtain ⟨l0, l1, d1, d2⟩ := H1 s D u v z l row
  obtain ⟨R, RB⟩ := H s D u v z l row
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have w1 := sm.w1; have e0 := sm.e0; have et0 := wf.et0
  have Se : (S + A) * P.et ≤ 1 / 100 := by
    rw [le_div_iff₀ pS] at eδ; linarith
  have Seh : (S + A) * P.h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left sm.he (by linarith)).trans Se
  have S0 : 0 < S := by linarith
  have χ0 : 0 < P.chi := by rw [Dat.chi]; positivity
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have tsχ : P.ts ≤ P.chi := (le_mul_of_one_le_left ts0.le w1).trans (P.wts w1)
  have χw : P.chi ≤ 1 / P.w ^ 2 := by
    rw [Dat.chi, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w1 (by norm_num))
  have Sw : S * (1 / P.w) ≤ 1 / 100 := by
    calc S * (1 / P.w) ≤ (S + A) * P.h := mul_le_mul (by linarith) (sm.iw2.trans (by linarith)) (by positivity) (by linarith)
      _ ≤ _ := Seh
  have Sχ : S * P.chi ≤ 1 / P.w := by
    calc S * P.chi ≤ S * (1 / P.w ^ 2) := by gcongr
      _ = (S * (1 / P.w)) * (1 / P.w) := by field_simp
      _ ≤ 1 * (1 / P.w) := by gcongr; linarith
      _ = _ := one_mul _
  have iw1 : 1 / P.w ≤ 1 := by rw [div_le_one w0]; exact w1
  have C₁S : C₁ * P.chi ≤ S * P.chi := by gcongr; linarith
  have lw : l ≤ 1 + 1 / P.w := l1.trans (by linarith)
  have l2 : l ≤ 2 := by linarith
  set ee := |1 - l| with hee
  have ee0 : 0 ≤ ee := abs_nonneg _
  have ee1 : ee ≤ 1 := by rw [hee, abs_le]; constructor <;> linarith
  have q2 : 0 ≤ P.w * ee + P.chi := by positivity
  refine ⟨l0, l1.trans (by linarith), ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := d1
    exact ⟨k, hk.trans (mul_le_mul_of_nonneg_right (by linarith) q2)⟩
  · intro X hX
    obtain ⟨a, b, -, -⟩ := H2 s D u v z l row X hX
    have c := H3 s D row.win z l row.rz row.rl l0 lw
    have e1 : P.et ≤ 1 := by linarith [sm.e2]
    set m := min l ee with hm
    have m0 : 0 ≤ m := le_min l0 ee0
    have t1 : |X - z - P.Hc s D l z| ≤ C₂ * P.h * m + C₂ * P.chi := by
      rcases min_choice l ee with h | h
      · rw [hm, h]
        have : C₂ * P.et * P.h * l ≤ C₂ * 1 * P.h * l := by gcongr
        linarith
      · rw [hm, h]; exact b
    have lm : l * ee ≤ 2 * m := by
      rcases min_choice l ee with h | h
      · rw [hm, h]; have := mul_le_mul_of_nonneg_left ee1 l0; linarith
      · rw [hm, h]; exact mul_le_mul_of_nonneg_right l2 ee0
    have t2 : |P.Hc s D l z - (1 - l) * P.H s D z| ≤ (2 * C₃ + 2) * P.h * m + C₃ * P.chi := by
      have e : P.Hc s D l z - (1 - l) * P.H s D z = (P.Hc s D l z - (1 - l) * P.H s D z + P.h * l * (1 - l)) - P.h * l * (1 - l) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have x : |P.h * l * (1 - l)| = P.h * (l * ee) := by rw [abs_mul, abs_of_nonneg (by positivity)]; ring
      rw [x]
      have y1 : C₃ * P.et * P.h * l * ee ≤ C₃ * 1 * P.h * (l * ee) := by
        rw [mul_assoc (C₃ * P.et * P.h)]; gcongr
      have y2 : C₃ * 1 * P.h * (l * ee) ≤ C₃ * 1 * P.h * (2 * m) := by gcongr
      have y3 : P.h * (l * ee) ≤ P.h * (2 * m) := by gcongr
      linarith
    have e : X - z - (1 - l) * P.H s D z = (X - z - P.Hc s D l z) + (P.Hc s D l z - (1 - l) * P.H s D z) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    have x1 := mul_le_mul_of_nonneg_right (show C₂ + (2 * C₃ + 2) ≤ S by linarith) (show 0 ≤ P.h * m by positivity)
    have x2 := mul_le_mul_of_nonneg_right (show C₂ + C₃ ≤ S by linarith) χ0.le
    linarith
  · intro D' hD hD'
    have hw3 : W3 P s D' := by
      obtain ⟨a, b, c⟩ := row.win
      have : 0 ≤ P.et * P.w := by positivity
      have := wf.eb; have := sm.h1
      exact ⟨a.trans (by linarith), b.trans hD, by linarith⟩
    have wf' := HWF s D' hw3
    have Ah : A * P.h ≤ 1 := by
      have : A * P.h ≤ (S + A) * P.h := by gcongr; linarith
      linarith
    have gen : ∀ (a : ℕ → ℝ) (c : ℝ), Pro K K₂ P s D a c → Cmp K₂ P s D a c → P.W s D z / 2 ≤ P.W s D c →
        P.Qp s D a c ≤ G * P.w * (ee + P.ts) * P.W s D z →
        ∃ c', |c' - c| ≤ S * (D' - D) * ee + S * P.chi ∧ P.F s D' c' = ∑ j ∈ range (s + 1), P.W s D' j * a j := fun a c pa ca hW hQ => by
      have W0 := R.nb.pos
      have Wc : 0 < P.W s D c := by linarith
      set Δ := D' - D with hΔ
      have Δ0 : 0 ≤ Δ := by linarith
      have Δh : Δ ≤ P.h := by linarith
      have ta : P.ta s D c = P.ts * P.W s D c := rfl
      have Q2 : K₂ * (A * (Δ / P.w)) * P.Qp s D a c ≤ A₂ / 4 * (Δ * (ee + P.ts)) * P.W s D c := by
        calc K₂ * (A * (Δ / P.w)) * P.Qp s D a c ≤ K₂ * (A * (Δ / P.w)) * (G * P.w * (ee + P.ts) * P.W s D z) := by gcongr
          _ = A₂ / 8 * (Δ * (ee + P.ts)) * P.W s D z := by rw [hA₂]; field_simp
          _ ≤ A₂ / 8 * (Δ * (ee + P.ts)) * (2 * P.W s D c) := by gcongr; linarith
          _ = _ := by ring
      have h1 : Δ ≤ 1 := by linarith [sm.h1]
      have tot : K₂ * (A * (Δ / P.w)) * P.Qp s D a c + 3 * P.ta s D c ≤ (A₂ / 4 * (Δ * ee) + (A₂ / 4 + 3) * P.ts) * P.W s D c := by
        have : A₂ / 4 * (Δ * P.ts) * P.W s D c ≤ A₂ / 4 * (1 * P.ts) * P.W s D c := by gcongr
        rw [ta]; linarith
      have sml : A₂ / 4 * (Δ * ee) + (A₂ / 4 + 3) * P.ts ≤ 1 := by
        have a1 : A₂ / 4 * (Δ * ee) ≤ (S + A) * (P.h * 1) := by gcongr; linarith
        have a2 : (A₂ / 4 + 3) * P.ts ≤ S * P.chi := by gcongr; linarith
        have : S * (1 / P.w) ≤ 1 / 100 := Sw
        have : 1 / P.w ≤ S * (1 / P.w) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have nb := HNb s D' c wf' (pa.hz.trans (by have : 0 ≤ P.et * P.t := mul_nonneg e0.le (Nat.cast_nonneg _); linarith))
      obtain ⟨c', x1, x2⟩ := HR P s D D' a c pa ca wf' nb hD hD' Ah hM2 (by
        have := mul_le_mul_of_nonneg_right sml Wc.le
        linarith)
      refine ⟨c', x1.trans ?_, x2⟩
      rw [div_le_iff₀ Wc]
      have b1 : A₂ / 2 * (Δ * ee) ≤ S * (Δ * ee) := by gcongr; linarith
      have b2 : (A₂ / 2 + 6) * P.ts ≤ S * P.chi := by gcongr; linarith
      have := mul_le_mul_of_nonneg_right (add_le_add b1 b2) Wc.le
      linarith
    refine ⟨gen u z R.pu R.cu (by linarith [R.nb.pos]) (RB.q1.trans ?_), gen v (z - l) R.pv R.cv (R.Wnear hM2 (by
      rw [abs_le]; constructor <;> linarith)) ?_⟩
    · have := R.nb.pos
      gcongr
    · have := R.qv hK hK₂ hC hB RB hM2 l2
      rwa [← hG] at this
  · intro k δ δ0 δ1 hz
    obtain ⟨a, b⟩ := d2 k δ δ0 δ1 hz
    have q : 0 ≤ P.w * ee + δ + P.chi := by positivity
    have m : C₁ * (P.w * ee + δ + P.chi) ≤ S * (P.w * ee + δ + P.chi) := mul_le_mul_of_nonneg_right (by linarith) q
    exact ⟨a.trans m, fun h => (b h).trans m⟩

end Corner

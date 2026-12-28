module

public import FixedProof.Corner.CalcRowB

@[expose] public section

/-! Lemma 11 (a), (d): the drop is at most one, the radius is near an integer, few sets of that size are missing. -/
open Finset
namespace Corner
variable {r : ℕ} {K K₂ M C B : ℝ} {P : Dat r} {s : ℕ} {D z l : ℝ} {u v : ℕ → ℝ}

theorem Dat.wts (P : Dat r) (w1 : 1 ≤ P.w) : P.w * P.ts ≤ P.chi := by
  have w0 : 0 < P.w := by linarith
  rw [Dat.ts, Dat.chi, show P.w ^ 98 = P.w * P.w ^ 97 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ w0.ne', one_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w1 (by norm_num))

theorem Rw.Wnear (R : Rw K K₂ M C P s D u v z l) (hM : 2 * M * P.h ≤ 1) {y : ℝ} (hy : |y - z| ≤ 3) :
    P.W s D z / 2 ≤ P.W s D y := by
  have a := (abs_le.1 (R.nb.W3 y hy)).1
  have W0 := R.nb.pos
  have : M * P.h * P.W s D z ≤ 1 / 2 * P.W s D z := by gcongr; linarith
  linarith

set_option maxRecDepth 20000 in
theorem Rw.basic (R : Rw K K₂ M C P s D u v z l) (RB : RwB B P s D u v z l) (hM : 2 * M * P.h ≤ 1) (hB : 1 ≤ B) :
    (∃ k : ℤ, |z - k| ≤ 1200 * B * (P.w * |1 - l| + P.chi)) ∧
    (∀ (K : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 4 → |z - K| ≤ δ →
      1 - u K ≤ (2 * B + 10) * (P.w * |1 - l| + δ + P.chi) ∧ (1 ≤ K → 1 - v (K - 1) ≤ (2 * B + 10) * (P.w * |1 - l| + δ + P.chi))) := by
  have wf := R.pu.wf
  have sm := wf.sm; have w0 := sm.w0; have w1 := sm.w1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wf.kk R.pu.hz
  set k := ⌈z⌉₊ with hk
  have W0 := R.nb.pos
  have Wk : P.W s D z / 2 ≤ P.W s D k := R.Wnear hM (by rw [abs_le]; constructor <;> linarith [a1.1, a1.2])
  have Wk1 : P.W s D z / 2 ≤ P.W s D (k - 1 : ℕ) := R.Wnear hM (by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, abs_le]; constructor <;> linarith [a1.1, a1.2])
  have wts := P.wts w1
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  set ee := |1 - l| with hee
  have ee0 : 0 ≤ ee := abs_nonneg _
  have q1 := RB.q1
  have ta : P.ta s D z = P.ts * P.W s D z := rfl
  -- the bound for `Q + 2 w τ W` relative to `W z`
  have QB : P.Qp s D u z + 2 * P.w * P.ta s D z ≤ (B * (P.w * ee) + (B + 2) * P.chi) * P.W s D z := by
    rw [ta]
    have : B * P.w * (ee + P.ts) * P.W s D z + 2 * P.w * (P.ts * P.W s D z) = (B * (P.w * ee) + (B + 2) * (P.w * P.ts)) * P.W s D z := by ring
    have h2 : (B * (P.w * ee) + (B + 2) * (P.w * P.ts)) * P.W s D z ≤ (B * (P.w * ee) + (B + 2) * P.chi) * P.W s D z := by
      gcongr
    linarith
  constructor
  · -- the radius is near an integer
    have c2 : (z - ((k:ℝ) - 1)) * ((k:ℝ) - z) * P.W s D k / 100 ≤ P.Qp s D u z := R.cu.c2
    set zt := z - ((k:ℝ) - 1) with hzt
    have zt0 : 0 ≤ zt := by linarith [a1.1]
    have zt1 : 0 ≤ 1 - zt := by linarith [a1.2]
    have e1 : (k:ℝ) - z = 1 - zt := by rw [hzt]; ring
    rw [e1] at c2
    have q0 := RB.q0
    have t0 : 0 ≤ P.ta s D z := by rw [ta]; positivity
    have zz : 0 ≤ zt * (1 - zt) := mul_nonneg zt0 zt1
    have h1 : zt * (1 - zt) * (P.W s D z / 2) ≤ zt * (1 - zt) * P.W s D k := mul_le_mul_of_nonneg_left Wk zz
    have key : zt * (1 - zt) * P.W s D z ≤ 200 * (B * (P.w * ee) + (B + 2) * P.chi) * P.W s D z := by
      have h2 : 0 ≤ 2 * P.w * P.ta s D z := by positivity
      linarith only [c2, h1, QB, h2]
    have key := le_of_mul_le_mul_right key W0
    have ch0 : 0 ≤ P.chi := by rw [Dat.chi]; positivity
    have Bc : P.chi ≤ B * P.chi := le_mul_of_one_le_left ch0 hB
    have b : 2 * (200 * (B * (P.w * ee) + (B + 2) * P.chi)) ≤ 1200 * B * (P.w * ee + P.chi) := by
      have : 0 ≤ B * (P.w * ee) := mul_nonneg (by linarith) (mul_nonneg (by linarith) ee0)
      linarith only [Bc, this]
    rcases le_total zt (1 / 2) with h | h
    · refine ⟨(k:ℤ) - 1, ?_⟩
      push_cast
      rw [← hzt, abs_of_nonneg zt0]
      have : zt ≤ 2 * (zt * (1 - zt)) := by nlinarith
      linarith only [this, key, b]
    · refine ⟨k, ?_⟩
      push_cast
      rw [abs_sub_comm, e1, abs_of_nonneg zt1]
      have : 1 - zt ≤ 2 * (zt * (1 - zt)) := by nlinarith
      linarith only [this, key, b]
  · intro Kn δ δ0 δ1 hK
    have hK' := abs_le.1 hK
    have kK : Kn = k ∨ Kn + 1 = k := by
      have u1 : (Kn:ℝ) < k + 1 := by linarith [a1.2]
      have u2 : (k:ℝ) - 1 < Kn + 1 := by linarith [a1.1]
      have u1 : Kn < k + 1 := by exact_mod_cast u1
      have u2 : k < Kn + 2 := by
        have : (k:ℝ) < Kn + 2 := by linarith
        exact_mod_cast this
      omega
    have ch0 : 0 ≤ P.chi := by rw [Dat.chi]; positivity
    have Bc0 : P.chi ≤ B * P.chi := le_mul_of_one_le_left ch0 hB
    set X := B * (P.w * ee) + (B + 2) * P.chi with hX
    have X0 : 0 ≤ X := by
      have : 0 ≤ B * (P.w * ee) := mul_nonneg (by linarith) (mul_nonneg (by linarith) ee0)
      linarith
    have c3 : P.W s D (k - 1 : ℕ) * (1 - u (k - 1)) ≤ P.Qu s D u z + 4 * P.w * P.ta s D z := R.cu.c3
    have c4 : P.W s D k * (1 - u k) ≤ P.Qu s D u z + 4 * P.w * P.ta s D z + 6 * ((k:ℝ) - z) * P.W s D k := R.cu.c4
    have QB' : P.Qu s D u z + 4 * P.w * P.ta s D z ≤ X * P.W s D z := by
      have := QB; rw [Dat.Qp] at this; linarith
    have gen : ∀ j : ℕ, P.W s D z / 2 ≤ P.W s D j → P.W s D j * (1 - u j) ≤ X * P.W s D z + 6 * δ * P.W s D j →
        1 - u j ≤ (2 * B + 10) * (P.w * ee + δ + P.chi) := by
      intro j hj hu
      have Wj : 0 < P.W s D j := by linarith
      have h2 : X * P.W s D z ≤ X * (2 * P.W s D j) := mul_le_mul_of_nonneg_left (by linarith) X0
      have h3 : (1 - u j) * P.W s D j ≤ (2 * X + 6 * δ) * P.W s D j := by linarith
      have h4 := le_of_mul_le_mul_right h3 Wj
      have p1 := mul_nonneg (by linarith : (0:ℝ) ≤ B) δ0
      have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ P.w) ee0
      have p3 := mul_nonneg (by linarith : (0:ℝ) ≤ B) (mul_nonneg (by linarith : (0:ℝ) ≤ P.w) ee0)
      rw [hX] at h4
      linarith only [h4, p1, p2, p3, δ0, ch0, Bc0]
    have uK : 1 - u Kn ≤ (2 * B + 10) * (P.w * ee + δ + P.chi) := by
      rcases kK with h | h
      · rw [h]
        refine gen k Wk ?_
        have : 6 * ((k:ℝ) - z) * P.W s D k ≤ 6 * δ * P.W s D k := by
          have : (k:ℝ) - z ≤ δ := by rw [← h]; linarith
          have : 0 ≤ P.W s D k := by linarith
          nlinarith
        linarith
      · have h' : Kn = k - 1 := by omega
        rw [h']
        refine gen (k - 1) Wk1 ?_
        have : 0 ≤ 6 * δ * P.W s D (k - 1 : ℕ) := mul_nonneg (by linarith) (by linarith)
        linarith
    refine ⟨uK, fun h1 => ?_⟩
    have := R.row.uv (Kn - 1)
    rw [Nat.sub_add_cancel h1] at this
    linarith
end Corner

namespace Corner

theorem Dat.Win.w3 {r : ℕ} {K : ℝ} {P : Dat r} {s : ℕ} {D : ℝ} (hw : P.Win s D) (e0 : 0 ≤ P.et) (ew : 1 ≤ P.et * P.w) :
    W3 P s D ∧ W3 P (s + 1) D := by
  obtain ⟨a, b, c⟩ := hw
  have w0 : 0 ≤ P.et * P.w := by linarith
  have a' := abs_le.1 a
  refine ⟨⟨a.trans (by linarith), b, c.trans (by have : 0 ≤ P.et * P.t := mul_nonneg e0 (Nat.cast_nonneg _); linarith)⟩,
    ⟨?_, b, c.trans (by have : 0 ≤ P.et * P.t := mul_nonneg e0 (Nat.cast_nonneg _); linarith)⟩⟩
  push_cast; rw [abs_le]; constructor <;> linarith

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- every row of the window comes with all the estimates of `Rw` and `RwB` -/
theorem rw_ev (r : ℕ) : ∃ K K₂ M C B : ℝ, 1 ≤ K ∧ 1 ≤ K₂ ∧ 1 ≤ M ∧ 1 ≤ C ∧ 1 ≤ B ∧ Ev r fun P =>
    2 * M * P.h ≤ 1 ∧ B * P.et ≤ 1 ∧ 3 * P.et ≤ 1 ∧ 1 ≤ P.et * P.w ∧ ∀ s D u v z l, P.Row s D u v z l → Rw K K₂ M C P s D u v z l ∧ RwB B P s D u v z l := by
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
  refine ⟨by nlinarith, hBe, e3, ew, fun s D u v z l row => ?_⟩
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

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 20000 in
/-- **Lemma 11 (a), (d)** -/
theorem row_basic (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D u v z l, P.Row s D u v z l →
    0 ≤ l ∧ l ≤ 1 + C * P.chi ∧ (∃ k : ℤ, |z - k| ≤ C * (P.w * |1 - l| + P.chi)) ∧
    (∀ (K : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 4 → |z - K| ≤ δ →
      1 - u K ≤ C * (P.w * |1 - l| + δ + P.chi) ∧ (1 ≤ K → 1 - v (K - 1) ≤ C * (P.w * |1 - l| + δ + P.chi))) := by
  obtain ⟨K, K₂, M, C, B, hK, hK₂, hM, hC, hB, H⟩ := rw_ev r
  refine ⟨1200 * B + 10, by linarith, H.imp fun P ⟨hM2, _, _, _, H⟩ => fun s D u v z l row => ?_⟩
  obtain ⟨R, RB⟩ := H s D u v z l row
  obtain ⟨d, f⟩ := R.basic RB hM2 hB
  have w1 := R.pu.wf.sm.w1
  have wts := P.wts w1
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have ts1 : P.ts ≤ P.chi := le_trans (le_mul_of_one_le_left ts0.le w1) wts
  have ch0 : 0 ≤ P.chi := ts0.le.trans ts1
  have ee0 : 0 ≤ P.w * |1 - l| := mul_nonneg (by linarith) (abs_nonneg _)
  have Bt : B * P.ts ≤ (1200 * B + 10) * P.chi := by
    have : B * P.ts ≤ B * P.chi := mul_le_mul_of_nonneg_left ts1 (by linarith)
    have : 0 ≤ 1200 * B * P.chi := by positivity
    linarith
  have q2 : 0 ≤ P.w * |1 - l| + P.chi := by linarith
  refine ⟨RB.l0, RB.l1.trans (by linarith), ?_, fun K δ δ0 δ1 hz => ?_⟩
  · obtain ⟨k, hk⟩ := d
    exact ⟨k, hk.trans (mul_le_mul_of_nonneg_right (by linarith) q2)⟩
  · obtain ⟨a, b⟩ := f K δ δ0 δ1 hz
    have q : 0 ≤ P.w * |1 - l| + δ + P.chi := by linarith
    have m : (2 * B + 10) * (P.w * |1 - l| + δ + P.chi) ≤ (1200 * B + 10) * (P.w * |1 - l| + δ + P.chi) := mul_le_mul_of_nonneg_right (by linarith) q
    exact ⟨a.trans m, fun h => (b h).trans m⟩
end Corner

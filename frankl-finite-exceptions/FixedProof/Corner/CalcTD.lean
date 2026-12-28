module

public import FixedProof.Corner.CalcTC

@[expose] public section

/-! Lemma 11 (e): part 4: the three bounds with explicit constants. -/
open Finset
namespace Corner
variable {r : ℕ} {K K₂ M M' C B A0 : ℝ} {P : Dat r} {s : ℕ} {D z l X : ℝ} {u v : ℕ → ℝ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- the three bounds with `τ = w^(-98)`, `e = |1 - l|`, `A` the constant of `J_main` -/
theorem Rw.T_bounds (hK : 1 ≤ K) (hB : 1 ≤ B) (R : Rw K K₂ M C P s D u v z l) (RB : RwB B P s D u v z l)
    (hM : 2 * M * P.h ≤ 1) (l2 : l ≤ 2) {A G T : ℝ} (hA : 1 ≤ A) (hG : 0 ≤ G)
    (hJ : |P.Jr s D u v z - P.lm * P.Qu s D u z| ≤ A * (P.et * P.h * (P.w * |1 - l|) + P.w * P.ts) * P.W s D z)
    (h1 : |T * P.W s D z| ≤ 3 * |P.Jr s D u v z / ((P.n - s : ℕ) : ℝ)|)
    (h2 : |T * P.W s D z - P.Jr s D u v z / ((P.n - s : ℕ) : ℝ)| ≤ G * P.et * |P.Jr s D u v z / ((P.n - s : ℕ) : ℝ)|) :
    |T| ≤ 120 * r * (P.et * P.h * l) + 12 * P.ts ∧
    |T| ≤ 6 * (K * (B + 2) + A) * (P.h * |1 - l| + P.ts) ∧
    |T - 2 * (P.h / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qu s D u z / P.W s D z)| ≤
      (2 * A + 2 * G * (K * (B + 2) + A)) * (P.et * P.h * |1 - l| + P.ts) := by
  have wf := R.pu.wf
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have w1 := sm.w1; have e0 := sm.e0
  have W0 := R.nb.pos
  have ta : P.ta s D z = P.ts * P.W s D z := rfl
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have N2 := wf.N2
  have N0 : 0 < ((P.n - s : ℕ) : ℝ) := by linarith
  obtain ⟨lm0, lm1⟩ := wf.lmb
  obtain ⟨-, -, v0, -⟩ := wf.Ds_le
  obtain ⟨-, -, dJ⟩ := R.J_l RB hM l2
  have l0 := RB.l0
  have q0 := RB.q0; have q1 := RB.q1
  rw [Dat.Qp] at q0 q1
  rw [ta] at q0 q1 dJ
  set N := ((P.n - s : ℕ) : ℝ) with hN
  set J := P.Jr s D u v z
  set W := P.W s D z
  set Q := P.Qu s D u z
  set e := |1 - l|
  have ee0 : 0 ≤ e := abs_nonneg _
  have iN : 1 / N ≤ 2 / P.w := by
    calc 1 / N ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) N2
      _ = _ := by field_simp
  have dN : ∀ {x Y : ℝ}, |x| ≤ Y → |x / N| ≤ 2 / P.w * Y := fun {x Y} h => by
    rw [abs_div, abs_of_pos N0, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul iN h (abs_nonneg _) (by positivity)
  have jN : |J / N| ≤ 2 / P.w * |J| := dN le_rfl
  have cancel : ∀ {Y : ℝ}, |T * W| ≤ Y * W → |T| ≤ Y := fun h => by
    rw [abs_mul, abs_of_pos W0] at h; exact le_of_mul_le_mul_right h W0
  have h1 : |T * W| ≤ 6 / P.w * |J| := h1.trans (by
    calc 3 * |J / N| ≤ 3 * (2 / P.w * |J|) := by gcongr
      _ = _ := by ring)
  set A5 := K * (B + 2) + A with hA5
  have A50 : 0 < A5 := by positivity
  have e1 : P.et ≤ 1 := by linarith [sm.e2]
  have J2 : |J| ≤ A5 * (P.h * (P.w * e) + P.w * P.ts) * W := by
    have Qb : |Q| ≤ (B * (P.w * e) + (B + 2) * (P.w * P.ts)) * W := by
      have x : 0 ≤ P.w * (P.ts * W) := by positivity
      have x1 : 0 ≤ B * (P.w * e) * W := by positivity
      have x2 : 0 ≤ B * (P.w * P.ts) * W := by positivity
      rw [abs_le]; constructor <;> linarith
    have ea : J = (J - P.lm * Q) + P.lm * Q := by ring
    have h1' : P.h ≤ 1 := by linarith [sm.h1]
    have Kh1 : K * P.h ≤ K * 1 := by gcongr
    calc |J| ≤ |J - P.lm * Q| + |P.lm * Q| := by nth_rewrite 1 [ea]; exact abs_add_le _ _
      _ ≤ A * (P.et * P.h * (P.w * e) + P.w * P.ts) * W + K * P.h * ((B * (P.w * e) + (B + 2) * (P.w * P.ts)) * W) := by
          refine add_le_add hJ ?_
          rw [abs_mul, abs_of_pos lm0]; gcongr
      _ = A * (P.et * P.h * (P.w * e)) * W + A * (P.w * P.ts) * W + K * B * (P.h * (P.w * e)) * W
          + K * P.h * ((B + 2) * (P.w * P.ts) * W) := by ring
      _ ≤ A * (1 * P.h * (P.w * e)) * W + A * (P.w * P.ts) * W + K * (B + 2) * (P.h * (P.w * e)) * W
          + K * 1 * ((B + 2) * (P.w * P.ts) * W) := by gcongr; linarith
      _ = _ := by rw [hA5]; ring
  refine ⟨cancel (h1.trans ?_), cancel (h1.trans ?_), ?_⟩
  · calc 6 / P.w * |J| ≤ 6 / P.w * (10 * (P.et * P.t) * (l * W) + 2 * P.w * (P.ts * W)) := by gcongr
      _ ≤ 6 / P.w * (10 * (P.et * (2 * r * P.h * P.w)) * (l * W) + 2 * P.w * (P.ts * W)) := by gcongr; exact wf.thi
      _ = _ := by field_simp; ring
  · calc 6 / P.w * |J| ≤ 6 / P.w * (A5 * (P.h * (P.w * e) + P.w * P.ts) * W) := by gcongr
      _ = _ := by field_simp
  · have main : |T * W - P.lm * Q / N| ≤ (2 * A + 2 * G * A5) * (P.et * P.h * e + P.ts) * W := by
      have ea : T * W - P.lm * Q / N = (T * W - J / N) + (J - P.lm * Q) / N := by ring
      rw [ea]; refine (abs_add_le _ _).trans ?_
      have x1 : |(J - P.lm * Q) / N| ≤ 2 / P.w * (A * (P.et * P.h * (P.w * e) + P.w * P.ts) * W) := dN hJ
      have x2 : G * P.et * |J / N| ≤ G * P.et * (2 / P.w * (A5 * (P.h * (P.w * e) + P.w * P.ts) * W)) := by
        gcongr; exact jN.trans (by gcongr)
      have x3 : G * P.et * (2 / P.w * (A5 * (P.h * (P.w * e) + P.w * P.ts) * W)) = 2 * G * A5 * (P.et * P.h * e) * W + P.et * (2 * G * A5 * P.ts * W) := by
        field_simp
      have x4 : P.et * (2 * G * A5 * P.ts * W) ≤ 1 * (2 * G * A5 * P.ts * W) := by gcongr
      have x5 : 2 / P.w * (A * (P.et * P.h * (P.w * e) + P.w * P.ts) * W) = 2 * A * (P.et * P.h * e + P.ts) * W := by field_simp
      linarith
    have ec : (T - 2 * (P.h / (P.v * N)) * (Q / W)) * W = T * W - P.lm * Q / N := by
      rw [Dat.lm]; field_simp
    rw [← ec, abs_mul, abs_of_pos W0] at main
    exact le_of_mul_le_mul_right main W0

end Corner

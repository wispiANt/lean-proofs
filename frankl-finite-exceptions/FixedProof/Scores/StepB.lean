module

public import FixedProof.Scores.PopE
public import FixedProof.Scores.StepA
public import FixedProof.Scores.Score43c
public import FixedProof.Scores.SizeE

@[expose] public section

/-! # Proposition 47, step (iii): the inequality (15.1) -/

open Finset
open scoped BigOperators Classical
namespace Last

/-- the errors of steps (i), (ii) and of Lemma 43(b) are small against `1 + |E T|` -/
theorem num15 {r x P m D L h κ μ C₉ EW Q A₁ C₄ Y : ℝ} (r3 : 3 ≤ r) (x0 : 0 ≤ x) (xD : x ≤ D) (hP : 0 < P) (hm : P ^ 2 = m) (D1 : 1 ≤ D) (L0 : 0 ≤ L) (hh : 0 ≤ h)
    (κ0 : 0 < κ) (κ1 : κ ≤ 1) (hD : D ≤ κ * P) (hL : L ≤ κ * P) (hhP : h * P ≤ κ) (hC : 0 ≤ C₉) (hA : 0 ≤ A₁) (hC4 : 0 ≤ C₄) (hY : Y ≤ κ) (EW0 : 0 ≤ EW)
    (hW : EW ≤ r * x + C₉ * (D ^ 2 / m))
    (hQ : Q ≤ 96 * r ^ 2 * L * EW + 22 * (r * x + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m) ^ 2 + 2 ^ 28 * r ^ 7 * D ^ 2 * (D + L) / m) :
    (1 + 6 * r) / P * Q + C₄ * ((2 + r * x) * D ^ 2 / m) + A₁ * (D ^ 2 * ((2 + r * x) / m + (12 * h + 24 * r * L / m) / P) + (μ ^ 2 + D ^ 2 / m) * EW + Y) ≤
      ((1 + 6 * r) * (96 * r ^ 2 * (r + C₉) + 44 * 2 ^ 32 * r ^ 10 + 2 ^ 29 * r ^ 7) + C₄ * (2 + r) + A₁ * (100 * r + C₉)) * (κ + μ ^ 2) * (1 + x) := by
  have r0 : 0 < r := by linarith
  have m0 : 0 < m := by rw [← hm]; positivity
  have X1 : 1 ≤ 1 + x := by linarith
  have q0 : 0 ≤ D ^ 2 / m := by positivity
  have q1 : D ^ 2 / m ≤ κ := by
    rw [div_le_iff₀ m0, ← hm]
    calc D ^ 2 ≤ (κ * P) ^ 2 := by gcongr
      _ = κ * κ * P ^ 2 := by ring
      _ ≤ κ * 1 * P ^ 2 := by gcongr
      _ = _ := by ring
  have q1' : D ^ 2 / m ≤ 1 := q1.trans κ1
  have w1 : EW ≤ (r + C₉) * (1 + x) := by
    have : C₉ * (D ^ 2 / m) ≤ C₉ * 1 := by gcongr
    have : 0 ≤ C₉ * x := by positivity
    nlinarith
  have lP : L / P ≤ κ := (div_le_iff₀ hP).2 hL
  have dP : D / P ≤ κ := (div_le_iff₀ hP).2 hD
  have hD1 : h * D ≤ 1 := by
    calc h * D ≤ h * (κ * P) := by gcongr
      _ = κ * (h * P) := by ring
      _ ≤ 1 * 1 := by gcongr; exact hhP.trans κ1
      _ = 1 := one_mul 1
  have B1 : r * x + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m ≤ 2 ^ 16 * r ^ 5 * (1 + x) := by
    have e1 : 16 * r * h * D = 16 * r * (h * D) := by ring
    have e2 : 2 ^ 15 * r ^ 5 * D ^ 2 / m = 2 ^ 15 * r ^ 5 * (D ^ 2 / m) := by ring
    have f1 : 16 * r * (h * D) ≤ 16 * r * 1 := by gcongr
    have f2 : 2 ^ 15 * r ^ 5 * (D ^ 2 / m) ≤ 2 ^ 15 * r ^ 5 * 1 := by gcongr
    have f3 : r ≤ r ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have f4 : r * x ≤ r ^ 5 * x := by gcongr
    have f5 : 0 ≤ r ^ 5 * x := by positivity
    rw [e1, e2]; linarith
  have B0 : 0 ≤ r * x + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m := by positivity
  have s1 : 96 * r ^ 2 * L * EW / P ≤ 96 * r ^ 2 * (r + C₉) * κ * (1 + x) := by
    calc _ = 96 * r ^ 2 * (L / P) * EW := by ring
      _ ≤ 96 * r ^ 2 * κ * ((r + C₉) * (1 + x)) := by gcongr
      _ = _ := by ring
  have s2 : 22 * (r * x + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m) ^ 2 / P ≤ 44 * 2 ^ 32 * r ^ 10 * κ * (1 + x) := by
    calc _ ≤ 22 * (2 ^ 16 * r ^ 5 * (1 + x)) ^ 2 / P := by gcongr
      _ = 22 * 2 ^ 32 * r ^ 10 * ((1 + x) / P) * (1 + x) := by ring
      _ ≤ 22 * 2 ^ 32 * r ^ 10 * (2 * (D / P)) * (1 + x) := by
          have : (1 + x) / P ≤ 2 * (D / P) := by rw [← mul_div_assoc]; gcongr; linarith
          gcongr
      _ ≤ 22 * 2 ^ 32 * r ^ 10 * (2 * κ) * (1 + x) := by gcongr
      _ = _ := by ring
  have s3 : 2 ^ 28 * r ^ 7 * D ^ 2 * (D + L) / m / P ≤ 2 ^ 29 * r ^ 7 * κ * (1 + x) := by
    calc _ = 2 ^ 28 * r ^ 7 * (D ^ 2 / m) * (D / P + L / P) := by ring
      _ ≤ 2 ^ 28 * r ^ 7 * 1 * (κ + κ) := by gcongr
      _ = 2 ^ 29 * r ^ 7 * κ * 1 := by ring
      _ ≤ _ := by gcongr
  have p2 : (1 + 6 * r) / P * Q ≤ (1 + 6 * r) * (96 * r ^ 2 * (r + C₉) + 44 * 2 ^ 32 * r ^ 10 + 2 ^ 29 * r ^ 7) * κ * (1 + x) := by
    calc _ ≤ (1 + 6 * r) / P * (96 * r ^ 2 * L * EW + 22 * (r * x + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m) ^ 2 + 2 ^ 28 * r ^ 7 * D ^ 2 * (D + L) / m) := by gcongr
      _ = (1 + 6 * r) * (96 * r ^ 2 * L * EW / P + 22 * (r * x + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m) ^ 2 / P + 2 ^ 28 * r ^ 7 * D ^ 2 * (D + L) / m / P) := by ring
      _ ≤ (1 + 6 * r) * (96 * r ^ 2 * (r + C₉) * κ * (1 + x) + 44 * 2 ^ 32 * r ^ 10 * κ * (1 + x) + 2 ^ 29 * r ^ 7 * κ * (1 + x)) := by gcongr
      _ = _ := by ring
  have a1 : 2 + r * x ≤ (2 + r) * (1 + x) := by nlinarith
  have p3 : C₄ * ((2 + r * x) * D ^ 2 / m) ≤ C₄ * (2 + r) * κ * (1 + x) := by
    calc _ = C₄ * ((2 + r * x) * (D ^ 2 / m)) := by ring
      _ ≤ C₄ * (((2 + r) * (1 + x)) * κ) := by gcongr
      _ = _ := by ring
  have t1 : D ^ 2 * ((2 + r * x) / m + (12 * h + 24 * r * L / m) / P) ≤ ((2 + r) + 12 + 24 * r) * κ * (1 + x) := by
    calc _ = (2 + r * x) * (D ^ 2 / m) + 12 * (D ^ 2 / m) * (h * P) + 24 * r * (D ^ 2 / m) * (L / P) := by rw [← hm]; field_simp; ring
      _ ≤ ((2 + r) * (1 + x)) * κ + 12 * 1 * κ + 24 * r * 1 * κ := by gcongr
      _ = ((2 + r) * (1 + x)) * κ + (12 + 24 * r) * κ * 1 := by ring
      _ ≤ ((2 + r) * (1 + x)) * κ + (12 + 24 * r) * κ * (1 + x) := by gcongr
      _ = _ := by ring
  have t2 : (μ ^ 2 + D ^ 2 / m) * EW ≤ (κ + μ ^ 2) * ((r + C₉) * (1 + x)) :=
    mul_le_mul (by linarith) w1 EW0 (by positivity)
  have t3 : Y ≤ κ * (1 + x) := hY.trans (le_mul_of_one_le_right κ0.le X1)
  have p4 : A₁ * (D ^ 2 * ((2 + r * x) / m + (12 * h + 24 * r * L / m) / P) + (μ ^ 2 + D ^ 2 / m) * EW + Y) ≤ A₁ * (100 * r + C₉) * (κ + μ ^ 2) * (1 + x) := by
    have : D ^ 2 * ((2 + r * x) / m + (12 * h + 24 * r * L / m) / P) + (μ ^ 2 + D ^ 2 / m) * EW + Y ≤ (100 * r + C₉) * (κ + μ ^ 2) * (1 + x) := by
      have g1 : 0 ≤ κ * (1 + x) := by positivity
      have g2 : 0 ≤ μ ^ 2 * (1 + x) := by positivity
      have g3 : 0 ≤ r * (κ * (1 + x)) := by positivity
      have g4 : 0 ≤ r * (μ ^ 2 * (1 + x)) := by positivity
      have g5 : 3 * (κ * (1 + x)) ≤ r * (κ * (1 + x)) := by gcongr
      have e1 : ((2 + r) + 12 + 24 * r) * κ * (1 + x) = 14 * (κ * (1 + x)) + 25 * (r * (κ * (1 + x))) := by ring
      have e2 : (κ + μ ^ 2) * ((r + C₉) * (1 + x)) = r * (κ * (1 + x)) + r * (μ ^ 2 * (1 + x)) + C₉ * (κ + μ ^ 2) * (1 + x) := by ring
      have e3 : (100 * r + C₉) * (κ + μ ^ 2) * (1 + x) = 100 * (r * (κ * (1 + x))) + 100 * (r * (μ ^ 2 * (1 + x))) + C₉ * (κ + μ ^ 2) * (1 + x) := by ring
      rw [e1] at t1; rw [e2] at t2; rw [e3]; linarith
    calc _ ≤ A₁ * ((100 * r + C₉) * (κ + μ ^ 2) * (1 + x)) := by gcongr
      _ = _ := by ring
  have κμ : κ ≤ κ + μ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  set K₁ := (1 + 6 * r) * (96 * r ^ 2 * (r + C₉) + 44 * 2 ^ 32 * r ^ 10 + 2 ^ 29 * r ^ 7) with hK₁
  have K0 : 0 ≤ K₁ := by positivity
  have p2' : K₁ * κ * (1 + x) ≤ K₁ * (κ + μ ^ 2) * (1 + x) := by gcongr
  have p3' : C₄ * (2 + r) * κ * (1 + x) ≤ C₄ * (2 + r) * (κ + μ ^ 2) * (1 + x) := by gcongr
  calc _ ≤ K₁ * (κ + μ ^ 2) * (1 + x) + C₄ * (2 + r) * (κ + μ ^ 2) * (1 + x) + A₁ * (100 * r + C₉) * (κ + μ ^ 2) * (1 + x) := by linarith
    _ = _ := by ring

/-- absorbing `ε₂ |E T|` -/
theorem absorb15 {r ET E2 h v ε ε₂ δ D : ℝ} (r3 : 3 ≤ r) (hh : 0 ≤ h) (v0 : 0 < v) (hv : 1 / v ≤ 2 * r) (E0 : 0 ≤ E2) (hE : E2 ≤ D ^ 2) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (h2 : 0 ≤ ε₂) (h2' : ε₂ ≤ ε / (32 * r)) (d0 : 0 ≤ δ) (hδ : δ ≤ ε / 8)
    (H : -ET ≤ h / v * E2 + δ + ε / 8 * (1 + h * D ^ 2) + ε₂ * (1 + |ET|)) : -ET ≤ h / v * E2 + ε * (1 + h * D ^ 2) := by
  have r0 : 0 < r := by linarith
  have a0 : 0 ≤ h / v * E2 := by positivity
  have w0 : 0 ≤ h * D ^ 2 := by positivity
  rcases le_total 0 ET with h0 | h0
  · have : 0 ≤ ε * (1 + h * D ^ 2) := by positivity
    linarith
  rw [abs_of_nonpos h0] at H
  have a1 : h / v * E2 ≤ 2 * r * (h * D ^ 2) := by
    calc _ = (1 / v) * (h * E2) := by ring
      _ ≤ 2 * r * (h * D ^ 2) := by gcongr
  have s1 : ε / (32 * r) ≤ 1 / 96 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have s3 : ε₂ * r ≤ ε / 32 := by
    calc _ ≤ ε / (32 * r) * r := by gcongr
      _ = _ := by field_simp
  have s4 : ε₂ ≤ ε / 96 := by nlinarith
  set y := -ET with hy
  have y0 : 0 ≤ y := by linarith
  have b1 : y ≤ 2 * (2 * r * (h * D ^ 2) + ε / 2 * (1 + h * D ^ 2) + ε₂) := by nlinarith
  have b2 : ε₂ * y ≤ ε₂ * (2 * (2 * r * (h * D ^ 2) + ε / 2 * (1 + h * D ^ 2) + ε₂)) := by gcongr
  have b3 : ε₂ * (2 * (2 * r * (h * D ^ 2) + ε / 2 * (1 + h * D ^ 2) + ε₂)) = 4 * (ε₂ * r) * (h * D ^ 2) + ε₂ * ε * (1 + h * D ^ 2) + 2 * ε₂ * ε₂ := by ring
  have b4 : 4 * (ε₂ * r) * (h * D ^ 2) ≤ 4 * (ε / 32) * (h * D ^ 2) := by gcongr
  have b5 : ε₂ * ε * (1 + h * D ^ 2) ≤ ε / 96 * 1 * (1 + h * D ^ 2) := by gcongr
  have b6 : 2 * ε₂ * ε₂ ≤ 2 * (ε / 96) * 1 := by gcongr; linarith
  have b7 : 0 ≤ ε * (h * D ^ 2) := by positivity
  linarith

end Last

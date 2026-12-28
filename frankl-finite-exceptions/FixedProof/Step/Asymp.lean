module

public import FixedProof.Last.Setting

@[expose] public section

/-! Range (I), `w ≤ t^(9/4)`: the numbers in terms of `X = t^(1/32)`. -/
open Finset Filter

namespace Last

theorem log_small : ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ X ≥ X₁, 32 * Real.log X ≤ X := by
  have h := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 32 by norm_num))
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  refine ⟨max a 1, le_max_right _ _, fun X hX => ?_⟩
  have h1 := ha X ((le_max_left _ _).trans hX)
  have h2 : 1 ≤ X := (le_max_right _ _).trans hX
  simp only [id, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (Real.log_nonneg h2), abs_of_nonneg (by linarith)] at h1
  linarith

theorem range_numbers {r : ℕ} (hr : 3 ≤ r) {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ A : ℝ, ∃ T : ℕ, ∀ x : Data r, T ≤ x.t → x.Range C₁ →
    x.w ≤ (x.t : ℝ) ^ (9 / 4 : ℝ) → ∃ X : ℝ, 1 ≤ X ∧ A ≤ X ∧ X ^ 32 = x.t ∧ x.h * X ^ 30 ≤ 1 ∧ 8 * (x.t : ℝ) ≤ x.w ∧ x.w ≤ X ^ 72 ∧ 1 ≤ x.h * (x.t : ℝ) ^ 2 ∧
      x.z ^ 2 ≤ C₂ * Real.log x.t ∧ Real.log (2 * x.w) / x.t * (1 + x.z) ^ 2 * X ≤ 1 ∧ 0 ≤ x.z ∧ 0 ≤ Real.log (2 * x.w) / x.t ∧
      (Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * X ^ 7 ≤ C₃ := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨X₁, hX1, L⟩ := log_small
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 8 * C₁ / r := ⟨_, rfl⟩
  have C20 : 0 < C₂ := by rw [hC₂]; positivity
  refine ⟨C₂, 12 * (1 + C₂) ^ 2, C20, by positivity, fun A => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = |A| + X₁ + C₁ + 8 * r + 6 * (1 + C₂) := ⟨_, rfl⟩
  have A0 := abs_nonneg A
  refine ⟨⌈B ^ 32⌉₊, fun x hT hR hw => ?_⟩
  have t1 := x.t_real
  have t0 : (0 : ℝ) < x.t := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (x.t : ℝ) ^ (1 / 32 : ℝ) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have Xt : X ^ 32 = x.t := by rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]; norm_num
  have BX : B ≤ X := by
    refine le_of_pow_le_pow_left₀ (n := 32) (by norm_num) X0.le ?_
    rw [Xt]; exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
  have X1 : 1 ≤ X := by linarith
  have XA : A ≤ X := by linarith [le_abs_self A]
  have L1 := L X (by linarith)
  have lt : Real.log x.t = 32 * Real.log X := by rw [← Xt, Real.log_pow]; norm_num
  have h0 := x.h_pos; have w0 := x.w_pos; have te := x.t_eq
  have th := x.th_lt hR
  have hh : x.h * X ^ 30 ≤ 1 := by
    have a1 : X ^ 32 * x.h ≤ C₁ / r * X := by rw [Xt]; refine th.le.trans ?_; rw [lt]; gcongr
    have a2 : C₁ / r ≤ X := (div_le_self hC₁.le (by linarith)).trans (by linarith)
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < X ^ 2)
    calc _ = X ^ 32 * x.h := by ring
      _ ≤ _ := a1
      _ ≤ X * X := by gcongr
      _ = _ := by ring
  have w8 : 8 * (x.t : ℝ) ≤ x.w := by
    have : r * x.h * 8 ≤ 1 := by
      calc _ = x.h * (8 * r) := by ring
        _ ≤ x.h * X ^ 30 := by gcongr; exact le_trans (by linarith) (le_self_pow₀ X1 (by norm_num))
        _ ≤ 1 := hh
    calc _ = (r * x.h * 8) * x.w := by rw [te]; ring
      _ ≤ 1 * x.w := by gcongr
      _ = _ := one_mul _
  have wX : x.w ≤ X ^ 72 := by
    refine hw.trans (le_of_eq ?_)
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]; norm_num
  have h1 : 1 ≤ x.h * (x.t : ℝ) ^ 2 := by
    have a1 : (x.t : ℝ) ≤ r * x.h * X ^ 72 := by
      calc (x.t : ℝ) = r * x.h * x.w := te
        _ ≤ _ := by gcongr
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < r * X ^ 72)
    have a2 : (r : ℝ) ≤ X ^ 24 := le_trans (by linarith) (le_self_pow₀ X1 (by norm_num))
    calc 1 * (r * X ^ 72) ≤ X ^ 24 * X ^ 72 := by rw [one_mul]; gcongr
      _ = X ^ 32 * (X ^ 32) ^ 2 := by rw [← pow_add, ← pow_mul, ← pow_add]
      _ = x.t * (x.t : ℝ) ^ 2 := by rw [Xt]
      _ ≤ (r * x.h * X ^ 72) * (x.t : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hp : x.p ≤ 1 / 2 := by
    refine x.p_le.trans ?_
    have a1 : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
    have a2 : x.h * 24 ≤ 1 := by
      refine le_trans ?_ hh; gcongr; exact le_trans (by linarith) (le_self_pow₀ X1 (by norm_num))
    linarith
  have z2 : x.z ^ 2 ≤ C₂ * Real.log x.t := by rw [hC₂]; exact x.z_sq_le hR hp
  have z0 : 0 ≤ x.z := by unfold Data.z; positivity
  have zX : (1 + x.z) ^ 2 ≤ 2 * (1 + C₂) * X := by
    have h3 : C₂ * Real.log x.t ≤ C₂ * X := by rw [lt]; gcongr
    nlinarith only [sq_nonneg (1 - x.z), h3, z2, X1]
  have lw0 : 0 ≤ Real.log (2 * x.w) := Real.log_nonneg (by linarith)
  have lw : Real.log (2 * x.w) ≤ 3 * X := by
    have a1 : 2 * x.w ≤ X ^ 73 := by
      calc _ ≤ X * X ^ 72 := by gcongr; linarith
        _ = _ := by ring
    have a2 := Real.log_le_log (by positivity) a1
    rw [Real.log_pow] at a2; push_cast at a2
    linarith [Real.log_nonneg X1]
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.log (2 * x.w) / x.t := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have b1 : β * X ^ 31 ≤ 3 := by
    rw [hβ, ← Xt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ 3 * X * X ^ 31 := by gcongr
      _ = _ := by ring
  rw [← hβ]
  refine ⟨X, X1, XA, Xt, hh, w8, wX, h1, z2, ?_, z0, β0, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < X ^ 29)
    calc β * (1 + x.z) ^ 2 * X * X ^ 29 ≤ β * (2 * (1 + C₂) * X) * X * X ^ 29 := by gcongr
      _ = β * X ^ 31 * (2 * (1 + C₂)) := by ring
      _ ≤ 3 * (2 * (1 + C₂)) := by gcongr
      _ ≤ X := by linarith
      _ ≤ X ^ 29 := le_self_pow₀ X1 (by norm_num)
      _ = _ := by ring
  · have c1 : 1 ≤ 12 * (1 + C₂) ^ 2 := by nlinarith only [C20]
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have e : (β ^ (1 / 4 : ℝ)) ^ 4 = β := by rw [← Real.rpow_natCast, ← Real.rpow_mul β0]; norm_num
    refine le_trans ?_ (le_self_pow₀ c1 (by norm_num))
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < X ^ 1)
    calc _ = (β ^ (1 / 4 : ℝ)) ^ 4 * ((1 + x.z) ^ 2) ^ 2 * X ^ 28 * X ^ 1 := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ β * (2 * (1 + C₂) * X) ^ 2 * X ^ 28 * X ^ 1 := by rw [e]; gcongr
      _ = β * X ^ 31 * (4 * (1 + C₂) ^ 2) := by ring
      _ ≤ 3 * (4 * (1 + C₂) ^ 2) := by gcongr
      _ = 12 * (1 + C₂) ^ 2 * 1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ X1

end Last

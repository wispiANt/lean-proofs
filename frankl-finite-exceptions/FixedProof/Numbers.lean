module

public import FixedProof.Step.Asymp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The numerical estimates for range (II) of cube50, §§12 and 15.
We keep one explicit factor (X) in reserve, where (X^{16}=t). -/

open Filter
namespace Last

set_option maxHeartbeats 1000000 in
theorem range_two_numbers {r : ℕ} (hr : 3 ≤ r) {C₁ : ℝ} (hC₁ : 0 < C₁) (a : ℕ) :
    ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ ∀ A : ℝ, ∃ T : ℕ, ∀ x : Data r,
      T ≤ x.t → x.Range C₁ → (x.t : ℝ) ^ (9 / 4 : ℝ) < x.w →
      Real.log (2 * x.w) ≤ (x.t : ℝ) ^ (1 / (16 * (a + 4)) : ℝ) →
      ∃ X : ℝ, 2 ≤ X ∧ A ≤ X ∧ X ^ 16 = x.t ∧ X ^ 36 ≤ x.w ∧
        8 * (x.t : ℝ) ≤ x.w ∧ x.h * X ^ 2 ≤ C₁ / r ∧
        x.z ^ 2 ≤ C₂ * Real.log x.t ∧
        0 ≤ Real.log (2 * x.w) / x.t ∧
        Real.log (2 * x.w) / x.t * (1 + x.z) ^ 2 * X ≤ 1 ∧
        (Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * X ^ 2 ≤ C₃ ∧
        Real.log (2 * x.w) ^ (a + 3) ≤ X := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  let C₂ := 8 * C₁ / (r : ℝ)
  have C20 : 0 < C₂ := by positivity
  obtain ⟨X₁, X11, L⟩ := log_small
  refine ⟨C₂, 2 * (1 + C₂), C20, by positivity, fun A => ?_⟩
  let B := |A| + X₁ + 2 + 24 * C₁ / r + 2 * (1 + C₂)
  have B2 : 2 ≤ B := by dsimp [B]; linarith [abs_nonneg A, show 0 ≤ 24 * C₁ / (r : ℝ) by positivity]
  refine ⟨⌈B ^ 16⌉₊, fun x hT hR hw hlog => ?_⟩
  have t1 := x.t_real
  have t0 : (0 : ℝ) < x.t := by linarith
  let X := (x.t : ℝ) ^ (1 / 16 : ℝ)
  have X0 : 0 < X := by dsimp [X]; positivity
  have Xt : X ^ 16 = x.t := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    norm_num
  have BX : B ≤ X := by
    refine le_of_pow_le_pow_left₀ (n := 16) (by norm_num) X0.le ?_
    rw [Xt]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
  have X2 : 2 ≤ X := B2.trans BX
  have X1 : 1 ≤ X := by linarith
  have AX : A ≤ X := by
    dsimp [B] at BX
    linarith [le_abs_self A, show 0 ≤ 24 * C₁ / (r : ℝ) by positivity]
  have logt : Real.log x.t ≤ X := by
    have hx := L X (by
      dsimp [B] at BX
      linarith [abs_nonneg A, show 0 ≤ 24 * C₁ / (r : ℝ) by positivity])
    rw [← Xt, Real.log_pow]
    change 16 * Real.log X ≤ X
    linarith [Real.log_nonneg X1]
  have wX : X ^ 36 ≤ x.w := by
    refine le_trans (le_of_eq ?_) hw.le
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    norm_num
  have powX : ∀ j : ℕ, 1 ≤ j → X ≤ X ^ j :=
    fun j hj => le_self_pow₀ X1 (by omega)
  have tw : 8 * (x.t : ℝ) ≤ x.w := by
    rw [← Xt]
    refine le_trans ?_ wX
    have h8 : (8 : ℝ) ≤ X ^ 20 := le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 20)
      (pow_le_pow_left₀ (by norm_num) X2 20)
    calc
      (8 : ℝ) * X ^ 16 ≤ X ^ 20 * X ^ 16 := by gcongr
      _ = X ^ 36 := by rw [← pow_add]
  have h0 := x.h_pos
  have hX : x.h * X ^ 2 ≤ C₁ / r := by
    have h := (x.th_lt hR).le.trans (mul_le_mul_of_nonneg_left logt (by positivity : 0 ≤ C₁ / (r : ℝ)))
    rw [← Xt] at h
    refine le_of_mul_le_mul_right ?_ X0
    calc
      (x.h * X ^ 2) * X = x.h * X ^ 3 := by ring
      _ ≤ x.h * X ^ 16 := by gcongr; norm_num
      _ ≤ C₁ / r * X := by simpa [mul_comm] using h
  have hp : x.p ≤ 1 / 2 := by
    refine x.p_le.trans ?_
    have hx : 24 * C₁ / r ≤ X := by
      dsimp [B] at BX
      linarith [abs_nonneg A]
    have hh : x.h * 24 ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ X0
      calc
        x.h * 24 * X ≤ x.h * X ^ 2 * 24 := by
          have h := mul_le_mul_of_nonneg_left (powX 2 (by omega)) (show 0 ≤ x.h * 24 by positivity)
          linarith only [h, show x.h * 24 * X ^ 2 = x.h * X ^ 2 * 24 by ring]
        _ ≤ C₁ / r * 24 := by gcongr
        _ = 24 * C₁ / r := by ring
        _ ≤ 1 * X := by simpa only [one_mul] using hx
    have rr : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
    linarith
  have z2 : x.z ^ 2 ≤ C₂ * Real.log x.t := x.z_sq_le hR hp
  have z0 : 0 ≤ x.z := by unfold Data.z; positivity
  have zX : (1 + x.z) ^ 2 ≤ 2 * (1 + C₂) * X := by
    have h := mul_le_mul_of_nonneg_left logt C20.le
    nlinarith only [sq_nonneg (1 - x.z), h, z2, X1]
  let l := Real.log (2 * x.w)
  have l1 : 1 ≤ l := by
    rw [show l = Real.log (2 * x.w) from rfl, Real.le_log_iff_exp_le (mul_pos (by norm_num) x.w_pos)]
    have e := Real.exp_one_lt_d9.le
    linarith [tw]
  have lX : l ^ (a + 4) ≤ X := by
    refine (pow_le_pow_left₀ (by linarith) hlog _).trans (le_of_eq ?_)
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    congr 1
    push_cast
    field_simp
  have lX' : l ≤ X := (le_self_pow₀ l1 (by omega)).trans lX
  have β0 : 0 ≤ l / x.t := div_nonneg (by linarith only [l1]) t0.le
  have βX : l / x.t * X ^ 15 ≤ 1 := by
    rw [← Xt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      l * X ^ 15 ≤ X * X ^ 15 := by gcongr
      _ = 1 * X ^ 16 := by ring
  refine ⟨X, X2, AX, Xt, wX, tw, hX, z2, β0, ?_, ?_,
    (pow_le_pow_right₀ l1 (by omega)).trans lX⟩
  · have hc : 2 * (1 + C₂) ≤ X := by
      dsimp [B] at BX
      linarith [abs_nonneg A, show 0 ≤ 24 * C₁ / (r : ℝ) by positivity]
    refine le_of_mul_le_mul_right ?_ (show 0 < X ^ 13 by positivity)
    calc
      l / x.t * (1 + x.z) ^ 2 * X * X ^ 13
        ≤ l / x.t * (2 * (1 + C₂) * X) * X * X ^ 13 := by gcongr
      _ = l / x.t * X ^ 15 * (2 * (1 + C₂)) := by ring
      _ ≤ 1 * (2 * (1 + C₂)) := by gcongr
      _ ≤ 1 * X ^ 13 := by simpa using hc.trans (powX 13 (by omega))
  · have fourth : ((l / x.t) ^ (1 / 4 : ℝ)) ^ 4 = l / x.t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul β0]
      norm_num
    have c1 : 1 ≤ 2 * (1 + C₂) := by linarith
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    calc
      ((l / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * X ^ 2) ^ 4
        = (l / x.t) * ((1 + x.z) ^ 2) ^ 2 * X ^ 8 := by rw [mul_pow, mul_pow, fourth]; ring
      _ ≤ (l / x.t) * (2 * (1 + C₂) * X) ^ 2 * X ^ 8 := by gcongr
      _ = (l / x.t * X ^ 10) * (2 * (1 + C₂)) ^ 2 := by ring
      _ ≤ 1 * (2 * (1 + C₂)) ^ 2 := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ X1 (by norm_num)) β0).trans βX
      _ ≤ (2 * (1 + C₂)) ^ 4 := by rw [one_mul]; exact pow_le_pow_right₀ c1 (by norm_num)

end Last

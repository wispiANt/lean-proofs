module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

namespace FranklWangUniform

/-- Per-step numerical comparison used in the middle-rank product estimate. A gain whose linear
factor decreases by at least (1/T) cannot grow when the trace density
increases by at most the factor (1+1/T). -/
theorem middle_step {D₁ D₂ c₁ c₂ T : ℚ}
    (hD : 0 ≤ D₁) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hT : 1 ≤ T)
    (hD₂ : D₂ ≤ D₁ * (1 + 1 / T)) (hc : c₂ ≤ c₁ * (1 - 1 / T)) :
    D₂ * c₂ ≤ D₁ * c₁ := by
  have hT₀ : 0 < T := by linarith
  have hplus : 0 ≤ 1 + 1 / T := by positivity
  have hmul : (1 + 1 / T) * (1 - 1 / T) ≤ 1 := by
    nlinarith only [sq_nonneg (1 / T)]
  calc
    D₂ * c₂ ≤ (D₁ * (1 + 1 / T)) * c₂ := mul_le_mul_of_nonneg_right hD₂ hc₂
    _ ≤ (D₁ * (1 + 1 / T)) * (c₁ * (1 - 1 / T)) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg hD hplus)
    _ = (D₁ * c₁) * ((1 + 1 / T) * (1 - 1 / T)) := by ring
    _ ≤ D₁ * c₁ := by
      simpa using mul_le_mul_of_nonneg_left hmul (mul_nonneg hD hc₁)

/-- The middle-rank product estimate in a positive trace fiber. This is the
finite iteration of the preceding step, with (s=j-ell). -/
theorem middle_product_le (D : ℕ → ℚ) (B T : ℚ) (s : ℕ)
    (hB : 0 < B) (hT : 0 ≤ T)
    (hD : ∀ b ≤ s, 0 ≤ D b)
    (hstep : ∀ b < s, D (b + 1) ≤ D b * (1 + 1 / T)) :
    D s * ((T - s) / B) ≤ D 0 * (T / B) := by
  by_cases hSl : (s : ℚ) < T
  · have step (b : ℕ) : b ≤ s → D b * ((T - b) / B) ≤ D 0 * (T / B) := by
      induction b with
      | zero => intro _; simp
      | succ b ih =>
        intro hb
        have hSb : (b : ℚ) + 1 ≤ s := by exact_mod_cast hb
        have hTb : (b : ℚ) + 1 < T := hSb.trans_lt hSl
        have hT1 : 1 ≤ T := by
          have : (0 : ℚ) ≤ b := by positivity
          linarith
        have hTb' : (0 : ℚ) ≤ T - (b : ℚ) - 1 := by linarith
        have hT0 : T ≠ 0 := by linarith
        have hc : (T - ((b + 1 : ℕ) : ℚ)) / B ≤ ((T - b) / B) * (1 - 1 / T) := by
          have hg : 0 ≤ (b : ℚ) / (B * T) := by positivity
          push_cast
          calc
            _ = ((T - b) / B) * (1 - 1 / T) - (b : ℚ) / (B * T) := by
              field_simp
              ring
            _ ≤ _ := sub_le_self _ hg
        have h₁ : 0 ≤ (T - (b : ℚ)) / B := div_nonneg (by linarith) hB.le
        have h₂ : 0 ≤ (T - ((b + 1 : ℕ) : ℚ)) / B := div_nonneg (by push_cast; linarith) hB.le
        exact (middle_step (hD b (by omega)) h₁ h₂ hT1 (hstep b (by omega)) hc).trans
          (ih (by omega))
    exact step s le_rfl
  · exact (mul_nonpos_of_nonneg_of_nonpos (hD s le_rfl)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hB.le)).trans
      (mul_nonneg (hD 0 (Nat.zero_le s)) (div_nonneg hT hB.le))


/-- The ratio of successive trace densities in the middle-rank estimate, written in product form. -/
theorem trace_density_step {q b r : ℕ} (hr : r ≤ b) (hq : b + 1 + r ≤ q) :
    ((q - 2 * r).choose (b + 1 - r) : ℚ) / q.choose (b + 1) =
      (((q - 2 * r).choose (b - r) : ℚ) / q.choose b) *
        (1 + (r : ℚ) * (q - 2 * (b : ℚ) - 1) / ((b + 1 - (r : ℚ)) * (q - (b : ℚ)))) := by
  have h₁ := congrArg (fun n : ℕ => (n : ℚ)) (Nat.choose_succ_right_eq (q - 2 * r) (b - r))
  have h₂ := congrArg (fun n : ℕ => (n : ℚ)) (Nat.choose_succ_right_eq q b)
  push_cast at h₁ h₂
  rw [show b - r + 1 = b + 1 - r by omega] at h₁
  have e₁ : ((q - 2 * r - (b - r) : ℕ) : ℚ) = (q : ℚ) - b - r := by
    push_cast [Nat.cast_sub (show 2 * r ≤ q by omega),
      Nat.cast_sub (show b - r ≤ q - 2 * r by omega), Nat.cast_sub hr]
    ring
  have e₂ : ((b - r : ℕ) : ℚ) + 1 = (b : ℚ) + 1 - r := by
    rw [Nat.cast_sub hr]
    ring
  have e₃ : ((q - b : ℕ) : ℚ) = (q : ℚ) - b := Nat.cast_sub (by omega)
  rw [e₁, e₂] at h₁
  rw [e₃] at h₂
  have hbq : (b : ℚ) < q := by exact_mod_cast (by omega : b < q)
  have hrb : (r : ℚ) ≤ b := by exact_mod_cast hr
  have hr' : (b : ℚ) + 1 - r ≠ 0 := by linarith
  have hb' : (b : ℚ) + 1 ≠ 0 := by positivity
  have hq' : (q : ℚ) - b ≠ 0 := by linarith
  have hchoose : (q.choose b : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : b ≤ q)).ne'
  rw [(eq_div_iff hr').mpr h₁, (eq_div_iff hb').mpr h₂]
  field_simp
  ring

end FranklWangUniform

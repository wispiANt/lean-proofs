module

public import Joined.Short.Contraction

@[expose] public section

/-! §27.1(d): the iteration in `L` with `⌊ε log 𝖠₂ / log Q⌋` steps, `Q = 8q`. -/

open Finset Filter Window WindowRanks

namespace WindowShort

/-- The number of steps in 27.1(d). -/
noncomputable def stepCount (ε A Q : ℝ) : ℕ := ⌊ε * Real.log A / Real.log Q⌋₊

theorem stepCount_bounds {ε A Q : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) (hQ : 1 < Q) :
    Q^(stepCount ε A Q) ≤ A^ε ∧ A^ε ≤ Q^(stepCount ε A Q + 1) := by
  have hl : 0 < Real.log Q := Real.log_pos hQ
  have hQ₀ : 0 < Q := by linarith
  have hA₀ : 0 < A := by linarith
  have e : A^ε = Real.exp (ε * Real.log A) := by rw [Real.rpow_def_of_pos hA₀, mul_comm]
  have eQ (n : ℕ) : Q^n = Real.exp (n * Real.log Q) := by
    rw [Real.exp_nat_mul, Real.exp_log hQ₀]
  have hx : 0 ≤ ε * Real.log A / Real.log Q :=
    div_nonneg (mul_nonneg hε.le (Real.log_nonneg hA)) hl.le
  rw [e, eQ, eQ, Real.exp_le_exp, Real.exp_le_exp]
  constructor
  · exact (le_div_iff₀ hl).mp (Nat.floor_le hx)
  · have := (Nat.lt_floor_add_one (ε * Real.log A / Real.log Q)).le
    push_cast
    exact (div_le_iff₀ hl).mp this

/-- **27.1(d).** Let `x_k = L_k d_{L_k}` along `L_{k+1} = Q L_k`, with `x₀ ≤ C₀ S` and
`x_{k+1} ≤ C 𝖡 + θ x_k`, `θ ≤ Q^{-p}`, `ε p ≥ 1`. After the steps above `x_n = O_Q(𝖡)`. -/
theorem iterated_rejection {x : ℕ → ℝ} {S B C C₀ θ Q ε : ℝ} {p : ℕ} (hB : 0 < B)
    (hSB : B ≤ S) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hQ : 1 < Q) (hε : 0 < ε) (hp : 1 ≤ ε * p)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2) (hθQ : θ * Q^p ≤ 1) (h₀ : x 0 ≤ C₀ * S)
    (h : ∀ k < stepCount ε (S / B) Q, x (k + 1) ≤ C * B + θ * x k) :
    x (stepCount ε (S / B) Q) ≤ (2 * C + C₀ * Q^p) * B := by
  let n := stepCount ε (S / B) Q
  let A := S / B
  have hA : 1 ≤ A := (one_le_div hB).mpr hSB
  have hA₀ : 0 < A := by linarith
  have hQ₀ : 0 < Q := by linarith
  have h₁ := iterate_contraction (mul_nonneg hC hB.le) hθ hθ' n h
  have h₂ : A ≤ (Q^p)^n * Q^p := by
    calc A = A^(1 : ℝ) := (Real.rpow_one A).symm
      _ ≤ A^(ε * p) := Real.rpow_le_rpow_of_exponent_le hA hp
      _ = (A^ε)^p := by rw [Real.rpow_mul hA₀.le, Real.rpow_natCast]
      _ ≤ (Q^(n + 1))^p :=
        pow_le_pow_left₀ (by positivity) (stepCount_bounds hε hA hQ).2 p
      _ = (Q^p)^n * Q^p := by ring
  have h₃ : θ^n * (Q^p)^n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) hθQ
  have h₄ : θ^n * A ≤ Q^p := by
    calc θ^n * A ≤ θ^n * ((Q^p)^n * Q^p) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = θ^n * (Q^p)^n * Q^p := by ring
      _ ≤ 1 * Q^p := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = Q^p := one_mul _
  have hS : S = A * B := by simp only [A]; field_simp
  have h₅ : θ^n * x 0 ≤ C₀ * Q^p * B := by
    calc θ^n * x 0 ≤ θ^n * (C₀ * S) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = θ^n * A * (C₀ * B) := by rw [hS]; ring
      _ ≤ Q^p * (C₀ * B) := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = C₀ * Q^p * B := by ring
  change x n ≤ _
  linarith

end WindowShort

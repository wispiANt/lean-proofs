module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Distribution.TemperateGrowth

@[expose] public section

open scoped ContDiff

namespace Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exponential contributes its own value to the jet bound. Only the
positive-order derivatives of its exponent enter the remaining factor. -/
theorem norm_exp_jet_le {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) {D : ℝ}
    (hD : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k f x‖ ≤ D ^ k) :
    ‖iteratedFDeriv ℝ n (fun x => Real.exp (f x)) x‖ ≤
      n.factorial * Real.exp (f x) * D ^ n := by
  apply norm_iteratedFDeriv_comp_le Real.contDiff_exp hf (by simp) x _ hD
  intro k _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- On a fixed order range the normalized Gaussian and the linear growth
from the saturation can be bounded together, before any row data. -/
theorem exp_weighted_jet_le {ι : Type*} (f : ι → E → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (n d : ℕ) {a B D : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (upper : ∀ i x, f i x ≤ -a * ‖x‖ ^ 2 + B * (1 + ‖x‖))
    (bounds : ∀ i x k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ D * (1 + ‖x‖) ^ d) :
    ∃ C > 0, ∀ i k, k ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ k (fun x => Real.exp (f i x)) x‖ ≤ C * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
  let K := B + (d * n : ℕ)
  let C := n.factorial * D ^ n * Real.exp (B + K ^ 2 / (2 * a))
  have D0 : 0 ≤ D := zero_le_one.trans hD
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro i k hk x
  let u := ‖x‖
  let W := D * (1 + u) ^ d
  have u0 : 0 ≤ u := norm_nonneg _
  have W1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hD
    (one_le_pow₀ (by linarith only [u0] : 1 ≤ 1 + u))
  have jet := norm_exp_jet_le (hf i) k x (D := W) fun j hj hjk =>
    (bounds i x j hj (hjk.trans hk)).trans (by
      change W ≤ W ^ j
      simpa using pow_le_pow_right₀ W1 hj)
  have maxorder : (k.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hk
  have poly : (1 + u) ^ (d * n) ≤ Real.exp ((d * n : ℕ) * u) := by
    have one := Real.add_one_le_exp u
    have huE : 1 + u ≤ Real.exp u := by linarith only [one]
    have q := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + u) huE (d * n)
    rw [← Real.exp_nat_mul] at q
    exact q
  have square : K * u ≤ a / 2 * u ^ 2 + K ^ 2 / (2 * a) := by
    apply le_of_mul_le_mul_right _ ha
    rw [show (a / 2 * u ^ 2 + K ^ 2 / (2 * a)) * a = a ^ 2 * u ^ 2 / 2 + K ^ 2 / 2 by field_simp]
    nlinarith only [sq_nonneg (a * u - K)]
  have exp_bound : f i x + (d * n : ℕ) * u ≤
      B + K ^ 2 / (2 * a) + -(a / 2) * u ^ 2 := by
    have hf' := upper i x
    change f i x ≤ -a * u ^ 2 + B * (1 + u) at hf'
    dsimp only [K] at square ⊢
    nlinarith only [hf', square]
  calc
    _ ≤ k.factorial * Real.exp (f i x) * W ^ k := jet
    _ ≤ n.factorial * Real.exp (f i x) * W ^ n := by
      gcongr
    _ = n.factorial * D ^ n * (Real.exp (f i x) * (1 + u) ^ (d * n)) := by
      unfold W
      rw [mul_pow, pow_mul]
      ring
    _ ≤ C * Real.exp (-(a / 2) * u ^ 2) := by
      unfold C
      rw [mul_assoc (n.factorial * D ^ n : ℝ), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ Real.exp (f i x) * Real.exp ((d * n : ℕ) * u) :=
          mul_le_mul_of_nonneg_left poly (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr exp_bound

end Nonlinear

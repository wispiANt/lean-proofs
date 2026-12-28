module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- Absorb the degree-at-least-two mixed term in the bounded-width
repartition inequality of §26.3(iv). -/
theorem absorb_repartition_term {d e rest b : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hb : 0 < b)
    (h : d ≤ rest + b⁻¹ * Real.sqrt (d * e)) :
    d ≤ (b⁻¹)^2 * e + 2 * rest := by
  rw [Real.sqrt_mul hd] at h
  have hsq := sq_nonneg (Real.sqrt d - b⁻¹ * Real.sqrt e)
  rw [sub_sq, Real.sq_sqrt hd, mul_pow, Real.sq_sqrt he] at hsq
  nlinarith

/-- After absorption, the half-rank inequality propagates the improved
polynomial exponent through all ranks. The use of k+1 includes rank zero. -/
theorem bounded_tail_bootstrap (d : ℕ → ℝ) (v a B C : ℝ) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hcoef : a * (2 : ℝ)^v ≤ 1/2)
    (hbudget : 2*B ≤ C) (k₀ : ℕ) (hk₀ : 0 < k₀)
    (hbase : ∀ k < k₀, d k ≤ C / ((k : ℝ) + 1)^v)
    (hstep : ∀ k ≥ k₀, d k ≤ a * d (k / 2) + B / ((k : ℝ) + 1)^v) :
    ∀ k, d k ≤ C / ((k : ℝ) + 1)^v := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < k₀
    · exact hbase k hk
    · have hk' := not_lt.mp hk
      have hhalf : k / 2 < k := by omega
      let x : ℝ := (k : ℝ) + 1
      let y : ℝ := ((k / 2 : ℕ) : ℝ) + 1
      have hx : 0 < x := by dsimp [x]; positivity
      have hy : 0 < y := by dsimp [y]; positivity
      have hxy : x ≤ 2*y := by
        have h : k+1 ≤ 2*(k/2+1) := by omega
        dsimp [x, y]
        exact_mod_cast h
      have hp : x^v ≤ (2 : ℝ)^v * y^v := by
        rw [← Real.mul_rpow (by norm_num) hy.le]
        exact Real.rpow_le_rpow hx.le hxy hv
      have hratio : C / y^v ≤ (2 : ℝ)^v * (C / x^v) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hy _)
          (Real.rpow_pos_of_pos hx _)]
        nlinarith only [mul_le_mul_of_nonneg_left hp hC]
      calc
        _ ≤ a * d (k / 2) + B / x^v := hstep k hk'
        _ ≤ a * (C / y^v) + B / x^v :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih _ hhalf) ha) _
        _ ≤ (1 / 2) * (C / x^v) + B / x^v := by
          apply add_le_add_left _ _
          exact (mul_le_mul_of_nonneg_left hratio ha).trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hcoef (by positivity))
        _ ≤ _ := by
          change _ ≤ C / x^v
          rw [← mul_div_assoc, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end WindowTree

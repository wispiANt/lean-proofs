module

public import Mathlib.Order.Interval.Finset.Fin
public import Joined.Components

@[expose] public section

/-! Edge clipping of a monotone coefficient vector (§6.2, Step 3). -/

open Finset

noncomputable section

namespace Diffuse

/-- A positive coefficient of a decreasing vector is controlled by all
the coefficients up to and including its position. -/
theorem decreasing_coeff_upper_energy {n : ℕ} (v : Vec n) (hv : Antitone v)
    (i : Fin n) (hi : 0 ≤ v i) : ((i.val : ℝ) + 1) * (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h : ((i.val : ℝ) + 1) * (v i) ^ 2 = ∑ j ∈ Iic i, (v i) ^ 2 := by
    simp [Fin.card_Iic, nsmul_eq_mul]
  rw [h]
  refine (sum_le_sum (fun j hj => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg (v j))
  have hji := hv (mem_Iic.mp hj)
  exact sq_le_sq' (by linarith) hji

/-- A negative coefficient of a decreasing vector is controlled by all
the coefficients from its position to the right end. -/
theorem decreasing_coeff_lower_energy {n : ℕ} (v : Vec n) (hv : Antitone v)
    (i : Fin n) (hi : v i ≤ 0) : ((n : ℝ) - i.val) * (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h : ((n : ℝ) - i.val) * (v i) ^ 2 = ∑ j ∈ Ici i, (v i) ^ 2 := by
    simp [Fin.card_Ici, nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt i.isLt)]
  rw [h]
  refine (sum_le_sum (fun j hj => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg (v j))
  have hji := hv (mem_Ici.mp hj)
  exact sq_le_sq.mpr (by rw [abs_of_nonpos hi, abs_of_nonpos (hji.trans hi)]; linarith)

def clipCoefficients {n : ℕ} (v : Vec n) (l u : Fin n) : Vec n :=
  WithLp.toLp 2 (fun i => v (max l (min u i)))

theorem clipCoefficients_antitone {n : ℕ} (v : Vec n) (hv : Antitone v) (l u : Fin n) :
    Antitone (clipCoefficients v l u) := by
  intro i j hij
  exact hv (max_le_max_left _ (min_le_min_left _ hij))

/-- The clipped vector has a coordinate bound from the lengths of the
two clipped ends, uniformly over the retained middle. -/
theorem clipCoefficients_abs_le {n : ℕ} (v : Vec n) (hv : Antitone v)
    (l u : Fin n) (hlu : l ≤ u) (b : ℝ) (hb : 0 < b)
    (hlo : b ≤ (l.val : ℝ) + 1) (hhi : b ≤ (n : ℝ) - u.val) (i : Fin n) :
    |clipCoefficients v l u i| ≤ ‖v‖ / Real.sqrt b := by
  let j := max l (min u i)
  have hj₀ : l ≤ j := le_max_left _ _
  have hj₁ : j ≤ u := max_le hlu (min_le_left _ _)
  have hreal₀ : (l.val : ℝ) ≤ j.val := by exact_mod_cast hj₀
  have hreal₁ : (j.val : ℝ) ≤ u.val := by exact_mod_cast hj₁
  have hj : b * (v j)^2 ≤ ‖v‖ ^ 2 := by
    by_cases hp : 0 ≤ v j
    · exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (v j))).trans
        (decreasing_coeff_upper_energy v hv j hp)
    · exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (v j))).trans
        (decreasing_coeff_lower_energy v hv j (le_of_not_ge hp))
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mpr
  change |v j| * Real.sqrt b ≤ ‖v‖
  have hsq : (|v j| * Real.sqrt b) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hb.le, mul_comm]
    exact hj
  simpa only [abs_of_nonneg (mul_nonneg (abs_nonneg (v j)) (Real.sqrt_nonneg b)),
    abs_of_nonneg (norm_nonneg v)] using sq_le_sq.mp hsq

end Diffuse

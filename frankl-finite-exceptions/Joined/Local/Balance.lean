module

public import Joined.Long.LocalMass

@[expose] public section

/-! The difference of the two sampling fractions in the error of the local mass, and the value of
the Gaussian mean near the centre. -/

open Finset Window WindowRanks WindowLong
open scoped BigOperators

namespace WindowLocal

/-- The difference of the two fractions `a₀` of the parts. -/
noncomputable def imbalance {a : Parameters} (b : Split a) : ℝ :=
  |(b.K : ℝ) / ((b.m : ℝ) - b.K) - b.g / ((b.N : ℝ) - b.g)|

/-- One part of `m` labels with rows of `k` labels, where `r` rows miss the part by `E`. -/
theorem fraction_near {r k m E : ℝ} (hr : 1 < r) (hk : 0 < k) (hm : 9 * k ≤ m)
    (hE : |m - r * k| ≤ E) : |k / (m - k) - 1 / (r - 1)| ≤ E / (8 * k * (r - 1)) := by
  have h1 : 0 < m - k := by linarith
  have h2 : 0 < r - 1 := by linarith
  have h0 : 0 ≤ E := (abs_nonneg _).trans hE
  rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2),
    show k * (r - 1) - (m - k) * 1 = -(m - r * k) by ring, abs_neg,
    div_le_div_iff₀ (mul_pos h1 h2) (by positivity)]
  refine mul_le_mul hE (mul_le_mul_of_nonneg_right (by linarith) h2.le) (by positivity) h0

/-- If `r` rows miss either part by at most `C r` labels, as on the free labels of a design, the
imbalance is `O(1/K)`. -/
theorem imbalance_le {a : Parameters} (b : Split a) {r C : ℝ} (hr : 2 ≤ r) (hC : 0 ≤ C)
    (hK : 0 < b.K) (hg : 0 < b.g) (hm : 9 * b.K ≤ b.m) (hN : 9 * b.g ≤ b.N)
    (h1 : |(b.m : ℝ) - r * b.K| ≤ C * r) (h2 : |(b.N : ℝ) - r * b.g| ≤ C * r) :
    imbalance b ≤ C / b.K + C / b.g := by
  have hK' : (0:ℝ) < b.K := by exact_mod_cast hK
  have hg' : (0:ℝ) < b.g := by exact_mod_cast hg
  have q1 := fraction_near (by linarith) hK' (by exact_mod_cast hm) h1
  have q2 := fraction_near (by linarith) hg' (by exact_mod_cast hN) h2
  have q {k : ℝ} (hk : 0 < k) : C * r / (8 * k * (r - 1)) ≤ C / k := by
    rw [div_le_div_iff₀ (by have : 0 < r - 1 := by linarith
                            positivity) hk]
    nlinarith only [mul_nonneg (mul_nonneg hC hk.le) (show 0 ≤ 7 * r - 8 by linarith)]
  have h := abs_sub_le ((b.K : ℝ) / ((b.m : ℝ) - b.K)) (1 / (r - 1)) (b.g / ((b.N : ℝ) - b.g))
  rw [abs_sub_comm (1 / (r - 1))] at h
  unfold imbalance
  linarith [q hK', q hg']

end WindowLocal

module

public import Joined.WindowMerge.SplitCovariancePower
public import Joined.WindowMerge.SplitCovarianceTransfer

@[expose] public section

namespace WindowMerge

/-- A covariance of two indicator tests is bounded by either
individual Bernoulli variance. -/
theorem indicator_covariance_marginal_bounds (p q z : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hz : 0 ≤ z) (hpq : p+q-1 ≤ z) (hZp : z ≤ p) (hZq : z ≤ q) :
    |z-p*q| ≤ p*(1-p) ∧ |z-p*q| ≤ q*(1-q) := by
  have hn (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
      (hpq : p+q-1 ≤ z) (hZp : z ≤ p) (hZq : z ≤ q) : |z-p*q| ≤ p*(1-p) := by
    rw [abs_le]
    constructor
    · by_cases h : q ≤ 1-p
      · have hh := mul_le_mul_of_nonneg_left h hp.1
        linarith only [hh,hz]
      · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr hp.2)
        nlinarith only [hh,hpq]
    · by_cases h : p ≤ q
      · have hh := mul_le_mul_of_nonneg_left h hp.1
        linarith only [hh,hZp]
      · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr hp.2)
        nlinarith only [hh,hZq]
  exact ⟨hn p q hp hq hpq hZp hZq,
    by simpa only [add_comm, mul_comm p q] using hn q p hq hp (by linarith) hZq hZp⟩

noncomputable def covarianceResidual (err z : ℝ) : ℝ :=
  if 0 ≤ z then max (z-err) 0 else -max (-z-err) 0

/-- Remove the additive comparison error before applying the
interpolated covariance estimate. The remaining signed kernel still
satisfies both pointwise Bernoulli bounds. -/
theorem covariance_residual_bounds (err z C A B : ℝ) (he : 0 ≤ err) (hC : 0 ≤ C)
    (hCov : |z| ≤ C+err) (hA : |z| ≤ A) (hB : |z| ≤ B) :
    |covarianceResidual err z| ≤ C ∧ |covarianceResidual err z| ≤ A ∧
      |covarianceResidual err z| ≤ B ∧ |z-covarianceResidual err z| ≤ err := by
  have hnorm : |covarianceResidual err z| = max (|z|-err) 0 := by
    unfold covarianceResidual
    by_cases hz : 0 ≤ z
    · rw [ite_eq_left hz,abs_of_nonneg (le_max_right _ _),abs_of_nonneg hz]
    · rw [ite_eq_right hz,abs_neg,abs_of_nonneg (le_max_right _ _),abs_of_nonpos (le_of_not_ge hz)]
  have hle : max (|z|-err) 0 ≤ |z| := max_le (sub_le_self _ he) (abs_nonneg _)
  refine ⟨by rw [hnorm]; exact max_le (by linarith only [hCov]) hC,
    by rw [hnorm]; exact hle.trans hA,
    by rw [hnorm]; exact hle.trans hB,?_⟩
  unfold covarianceResidual
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz]
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le (sub_le_self _ he) hz))]
    linarith only [le_max_left (z-err) 0]
  · rw [ite_eq_right hz,sub_neg_eq_add,show z+max (-z-err) 0 = -(-z-max (-z-err) 0) by ring,abs_neg]
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le (sub_le_self _ he) (neg_nonneg.mpr (le_of_not_ge hz))))]
    linarith only [le_max_left (-z-err) 0]

end WindowMerge

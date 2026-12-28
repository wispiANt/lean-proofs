module

public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset

/-- The positive-part expectation has a supporting affine function given by
the sign of the unperturbed score, including at atoms at zero. -/
theorem halfspace_envelope {Ω : Type*} (S : Finset Ω) (p v w : Ω → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (t : ℝ) :
    t * (∑ x ∈ S, p x * (if 0 ≤ v x then w x else 0)) ≤
      (∑ x ∈ S, p x * max 0 (v x + t * w x)) -
      (∑ x ∈ S, p x * max 0 (v x)) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro x hx
  have hpx := hp x hx
  by_cases hv : 0 ≤ v x
  · rw [ite_eq_left hv, max_eq_right hv, ← mul_sub]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hpx
    linarith [le_max_right (0 : ℝ) (v x + t * w x)]
  · rw [ite_eq_right hv, max_eq_left (le_of_not_ge hv)]
    simpa using mul_nonneg hpx (le_max_left (0 : ℝ) (v x + t * w x))

/-- The two perturbed positive-part means in §19.3 bound the squared
correlation with any centered orthogonal unit statistic. Both mean increments
must be controlled on the scale of the square of the perturbation. -/
theorem halfspace_correlation_sq {Ω : Type*} (S : Finset Ω) (p v w : Ω → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (t E : ℝ) (ht : 0 < t) (hE : 0 ≤ E)
    (hplus : (∑ x ∈ S, p x * max 0 (v x + t * w x)) -
      (∑ x ∈ S, p x * max 0 (v x)) ≤ E)
    (hminus : (∑ x ∈ S, p x * max 0 (v x + (-t) * w x)) -
      (∑ x ∈ S, p x * max 0 (v x)) ≤ E) :
    (∑ x ∈ S, p x * (if 0 ≤ v x then w x else 0))^2 ≤ (E / t)^2 := by
  let c := ∑ x ∈ S, p x * (if 0 ≤ v x then w x else 0)
  have hpos : t * c ≤ E := (halfspace_envelope S p v w hp t).trans hplus
  have hneg : -t * c ≤ E := (halfspace_envelope S p v w hp (-t)).trans hminus
  have habs : |c| ≤ E / t := abs_le.mpr ⟨by
    rw [← neg_div, div_le_iff₀ ht]
    nlinarith only [hneg], by
    rw [le_div_iff₀ ht]
    nlinarith only [hpos]⟩
  rw [← sq_abs c]
  exact (sq_le_sq₀ (abs_nonneg c) (div_nonneg hE ht.le)).2 habs

/-- When the variance changes by a nonnegative perturbation of size u,
its standard deviation changes by at most u / σ. -/
theorem sqrt_increment_le (σ u : ℝ) (hσ : 0 < σ) (hu : 0 ≤ u) :
    Real.sqrt (σ^2 + u) - σ ≤ u / σ := by
  have hroot : (Real.sqrt (σ^2 + u))^2 = σ^2 + u :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) hu)
  have hmono : σ ≤ Real.sqrt (σ^2 + u) := by
    calc
      σ = Real.sqrt (σ^2) := (Real.sqrt_sq hσ.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right hu)
  rw [le_div_iff₀ hσ]
  nlinarith [mul_nonneg (sub_nonneg.mpr hmono) (Real.sqrt_nonneg (σ^2 + u))]

end Location

module

public import FixedProof.Exceptional

@[expose] public section

open Finset

namespace Nonlinear
noncomputable section

/-- Finite Cauchy–Schwarz with nonnegative weights. -/
theorem weighted_cauchy {ι : Type*} (s : Finset ι) (p f g : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * |f i| * |g i|) ^ 2 ≤
      (∑ i ∈ s, p i * f i ^ 2) * (∑ i ∈ s, p i * g i ^ 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) (fun i _ => le_of_eq ?_)
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Replacing the recentred score pays the product of the residual and gap
second moments, together with the gap second moment itself. -/
theorem score_replacement {ι : Type*} (s : Finset ι) (p y y' z : ι → ℝ)
    (G : ι → ℝ → ℝ → ℝ) {C R H : ℝ} (hC : 0 ≤ C)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (gap : (∑ i ∈ s, p i * (y' i - y i) ^ 2) ≤ H ^ 2)
    (residual : (∑ i ∈ s, p i * (z i - y i) ^ 2) ≤ R ^ 2)
    (variation : ∀ i ∈ s, |G i (y' i) (z i) - G i (y i) (z i)| ≤
      C * |y' i - y i| * (|z i - y i| + |y' i - y i|)) :
    |∑ i ∈ s, p i * (G i (y' i) (z i) - G i (y i) (z i))| ≤ C * (H * R + H ^ 2) := by
  let d := fun i => y' i - y i
  let e := fun i => z i - y i
  have hc := weighted_cauchy s p d e hp
  have hr0 : 0 ≤ ∑ i ∈ s, p i * e i ^ 2 := sum_nonneg fun i hi =>
    mul_nonneg (hp i hi) (sq_nonneg _)
  have hc' : (∑ i ∈ s, p i * |d i| * |e i|) ≤ H * R := by
    have h := hc.trans (mul_le_mul gap residual hr0 (sq_nonneg H))
    have hh : 0 ≤ H * R := mul_nonneg hH hR
    nlinarith only [h, hh]
  have pointwise : (∑ i ∈ s, |p i * (G i (y' i) (z i) - G i (y i) (z i))|) ≤
      ∑ i ∈ s, C * (p i * |d i| * |e i| + p i * d i ^ 2) := by
    apply sum_le_sum
    intro i hi
    calc
      _ ≤ p i * (C * |d i| * (|e i| + |d i|)) := by
        rw [abs_mul, abs_of_nonneg (hp i hi)]
        exact mul_le_mul_of_nonneg_left (variation i hi) (hp i hi)
      _ = _ := by rw [← sq_abs (d i)]; ring
  calc
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans pointwise
    _ = C * ((∑ i ∈ s, p i * |d i| * |e i|) + ∑ i ∈ s, p i * d i ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hc' gap) hC

/-- Changing a density only costs its L² distance from one times the
quadratic observable's L² bound. The observable can include a cutoff
indicator, provided its pointwise quadratic upper bound holds. -/
theorem likelihood_replacement {ι : Type*} (s : Finset ι) (p density G e : ι → ℝ)
    {C L M : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (likelihood : (∑ i ∈ s, p i * (density i - 1) ^ 2) ≤ L ^ 2)
    (fourth : (∑ i ∈ s, p i * e i ^ 4) ≤ M ^ 2)
    (bound : ∀ i ∈ s, |G i| ≤ C * e i ^ 2) :
    |(∑ i ∈ s, p i * density i * G i) - ∑ i ∈ s, p i * G i| ≤ C * (L * M) := by
  let d := fun i => density i - 1
  let u := fun i => e i ^ 2
  have hu (i : ι) : 0 ≤ u i := sq_nonneg _
  have h := weighted_cauchy s p d u hp
  have fourth' : (∑ i ∈ s, p i * u i ^ 2) ≤ M ^ 2 := by
    simpa only [u, ← pow_mul] using fourth
  have hprod := h.trans (mul_le_mul likelihood fourth'
    (sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) (sq_nonneg L))
  have hsum : (∑ i ∈ s, p i * |d i| * |u i|) ≤ L * M := by
    nlinarith only [hprod, mul_nonneg hL hM]
  have eq : (∑ i ∈ s, p i * density i * G i) - ∑ i ∈ s, p i * G i =
      ∑ i ∈ s, p i * d i * G i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold d
    ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, C * (p i * |d i| * |u i|) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul, abs_of_nonneg (hp i hi), abs_of_nonneg (hu i)]
      exact (mul_le_mul_of_nonneg_left (bound i hi)
        (mul_nonneg (hp i hi) (abs_nonneg _))).trans_eq (by unfold u; ring)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum hC

end
end Nonlinear

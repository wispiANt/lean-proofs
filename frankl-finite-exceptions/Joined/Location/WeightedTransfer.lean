module

public import Joined.Location.Transfer

@[expose] public section

namespace Location

open Finset

/-- The clipped-loss transfer in §20.1 for a coupling with arbitrary finite
weights. Only outcomes on which one sign disagrees with the test contribute. -/
theorem weighted_clippedLoss_diff_sq {Ω : Type*} [DecidableEq Ω] (S E : Finset Ω)
    (p : Ω → ℝ) (accepted : Ω → Bool) (x y : Ω → ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a)
    (hSupport : ∀ a ∈ S, a ∉ E →
      (if accepted a then 0 ≤ x a else x a ≤ 0) ∧
      (if accepted a then 0 ≤ y a else y a ≤ 0)) :
    |∑ a ∈ S, p a * (clippedLoss (accepted a) (x a) - clippedLoss (accepted a) (y a))|^2 ≤
      (∑ a ∈ S ∩ E, p a) * ∑ a ∈ S, p a * (x a - y a)^2 := by
  classical
  let F := S ∩ E
  have hsubset : F ⊆ S := inter_subset_left
  let diff a := clippedLoss (accepted a) (x a) - clippedLoss (accepted a) (y a)
  have hF : (∑ a ∈ F, p a * diff a) = ∑ a ∈ S, p a * diff a := by
    apply sum_subset hsubset
    intro a ha hna
    obtain ⟨hx, hy⟩ := hSupport a ha (fun he => hna (mem_inter.mpr ⟨ha, he⟩))
    simp [diff, clippedLoss_zero_on_agreement _ _ hx, clippedLoss_zero_on_agreement _ _ hy]
  have hAbs : |∑ a ∈ F, p a * diff a| ≤ ∑ a ∈ F, p a * |x a - y a| := by
    apply (abs_sum_le_sum_abs (fun a => p a * diff a) F).trans
    apply sum_le_sum
    intro a ha
    rw [abs_mul, abs_of_nonneg (hp a (hsubset ha))]
    exact mul_le_mul_of_nonneg_left (clippedLoss_diff_le (accepted a) (x a) (y a)) (hp a (hsubset ha))
  have hsqrt (a : Ω) (ha : a ∈ F) : (Real.sqrt (p a))^2 = p a :=
    Real.sq_sqrt (hp a (hsubset ha))
  have hCS := sum_mul_sq_le_sq_mul_sq F (fun a => Real.sqrt (p a))
    (fun a => Real.sqrt (p a) * |x a - y a|)
  have hMul : (∑ a ∈ F, Real.sqrt (p a) * (Real.sqrt (p a) * |x a - y a|)) =
      ∑ a ∈ F, p a * |x a - y a| := by
    apply sum_congr rfl
    intro a ha
    rw [← mul_assoc, ← sq, hsqrt a ha]
  have hFirst : (∑ a ∈ F, (Real.sqrt (p a))^2) = ∑ a ∈ F, p a := sum_congr rfl hsqrt
  have hSecond : (∑ a ∈ F, (Real.sqrt (p a) * |x a - y a|)^2) =
      ∑ a ∈ F, p a * (x a - y a)^2 := by
    apply sum_congr rfl
    intro a ha
    rw [mul_pow, hsqrt a ha, sq_abs]
  rw [hMul, hFirst, hSecond] at hCS
  rw [← hF]
  calc
    _ ≤ (∑ a ∈ F, p a * |x a - y a|)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (sum_nonneg fun a ha =>
        mul_nonneg (hp a (hsubset ha)) (abs_nonneg _))).2 hAbs
    _ ≤ (∑ a ∈ F, p a) * ∑ a ∈ F, p a * (x a - y a)^2 := hCS
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsubset (fun a ha _ => mul_nonneg (hp a ha) (sq_nonneg _)))
      (sum_nonneg fun a ha => hp a (hsubset ha))

/-- Passing from one score to the other in a fixed tail, the new accepted
mass is bounded by the old mass at half the threshold and a second moment. -/
theorem weighted_transfer_negative_tail {Ω : Type*} (S : Finset Ω)
    (w f x y : Ω → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hf : ∀ a ∈ S, f a ∈ Set.Icc (0 : ℝ) 1) :
    (∑ a ∈ S, w a * (if y a < -δ then f a else 0)) ≤
      (∑ a ∈ S, w a * (if x a < -(δ / 2) then f a else 0)) +
        (∑ a ∈ S, w a * (x a - y a)^2) / (δ / 2)^2 := by
  rw [sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have hsq : 0 < (δ / 2)^2 := by positivity
  have herr : 0 ≤ w a * (x a - y a)^2 / (δ / 2)^2 :=
    div_nonneg (mul_nonneg (hw a ha) (sq_nonneg _)) hsq.le
  by_cases hy : y a < -δ
  · rw [ite_eq_left hy]
    by_cases hx : x a < -(δ / 2)
    · rw [ite_eq_left hx]
      linarith only [herr]
    · rw [ite_eq_right hx, mul_zero, zero_add]
      have hdiff : δ / 2 < |x a - y a| :=
        lt_of_not_ge fun h => hx (transfer_negative_tail hy h)
      have hs : (δ / 2)^2 ≤ (x a - y a)^2 := by
        rw [← sq_abs (x a - y a)]
        exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hdiff.le
      apply (le_div_iff₀ hsq).2
      calc
        _ ≤ w a * (δ / 2)^2 := by
          simpa using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hf a ha).2 (hw a ha)) hsq.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (hw a ha)
  · rw [ite_eq_right hy, mul_zero]
    apply add_nonneg _ herr
    apply mul_nonneg (hw a ha)
    split
    · exact (hf a ha).1
    · exact le_rfl

end Location

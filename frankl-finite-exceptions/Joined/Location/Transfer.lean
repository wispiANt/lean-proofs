module

public import Mathlib.Tactic

@[expose] public section

namespace Location

/-- The weighted disagreement in §20, before normalization at the new width. -/
def clippedLoss (accepted : Bool) (x : ℝ) : ℝ :=
  if accepted then min 1 (max 0 (-x)) else min 1 (max 0 x)

theorem clippedLoss_diff_le (accepted : Bool) (x y : ℝ) :
    |clippedLoss accepted x - clippedLoss accepted y| ≤ |x - y| := by
  have clamp (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    calc
      _ ≤ |max 0 a - max 0 b| := by
        simpa using abs_min_sub_min_le_max (1 : ℝ) (max 0 a) 1 (max 0 b)
      _ ≤ _ := by simpa using abs_max_sub_max_le_max (0 : ℝ) a 0 b
  cases accepted
  · exact clamp x y
  · have h := clamp (-x) (-y)
    rwa [show -x - -y = -(x - y) by ring, abs_neg] at h

/-- A score transfer can create a far negative value only from an old negative
value or from a change exceeding half of the tail threshold. -/
theorem transfer_negative_tail {x y δ : ℝ}
    (hy : y < -δ) (hclose : |x - y| ≤ δ / 2) : x < -(δ / 2) := by
  have h := (abs_le.mp hclose).2
  linarith

/-- When the two signs agree with the test, the transfer costs zero. -/
theorem clippedLoss_zero_on_agreement (accepted : Bool) (x : ℝ)
    (h : if accepted then 0 ≤ x else x ≤ 0) : clippedLoss accepted x = 0 := by
  cases accepted
  · simp only [Bool.false_eq_true, ite_false] at h
    simp [clippedLoss, max_eq_left h]
  · simp only [ite_true] at h
    simp [clippedLoss, max_eq_left (neg_nonpos.mpr h)]

/-- The precision bound on a fixed score window follows from clipped loss
with a constant depending only on the window radius. -/
theorem localLoss_le_clippedLoss (accepted : Bool) (x A : ℝ) :
    (if |x| ≤ A then |x| * |(if accepted then (1 : ℝ) else 0) -
      (if 0 ≤ x then 1 else 0)| else 0) ≤ max 1 A * clippedLoss accepted x := by
  have hscale : 0 ≤ max 1 A := zero_le_one.trans (le_max_left _ _)
  have hLoss : 0 ≤ clippedLoss accepted x := by
    cases accepted <;> simp [clippedLoss, le_min]
  by_cases hA : |x| ≤ A
  · rw [ite_eq_left hA]
    have h (y : ℝ) (hy : 0 ≤ y) (hyA : y ≤ A) : y ≤ max 1 A * min 1 y := by
      by_cases hy1 : y ≤ 1
      · rw [min_eq_right hy1]
        simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) A) hy
      · rw [min_eq_left (le_of_not_ge hy1), mul_one]
        exact hyA.trans (le_max_right _ _)
    cases accepted <;> by_cases hx : 0 ≤ x
    · simpa [clippedLoss, hx, max_eq_right hx, abs_of_nonneg hx] using
        h x hx (by simpa [abs_of_nonneg hx] using hA)
    · have hx' := le_of_not_ge hx
      simp [clippedLoss, hx, max_eq_left hx']
    · simp [clippedLoss, hx]
    · have hx' := le_of_not_ge hx
      simpa [clippedLoss, hx, max_eq_right (neg_nonneg.mpr hx'), abs_of_nonpos hx'] using
        h (-x) (neg_nonneg.mpr hx') (by simpa [abs_of_nonpos hx'] using hA)
  · rw [ite_eq_right hA]
    exact mul_nonneg hscale hLoss

/-- Sum the transfer error on the support where the scores may disagree with
the test. Apply this to the finite pairs in the embedding coupling. -/
theorem clippedLoss_sum_diff_sq {Ω : Type*} (S T : Finset Ω)
    (accepted : Ω → Bool) (x y : Ω → ℝ)
    (hSupport : ∀ a ∈ S, a ∉ T →
      (if accepted a then 0 ≤ x a else x a ≤ 0) ∧
      (if accepted a then 0 ≤ y a else y a ≤ 0)) :
    |∑ a ∈ S, (clippedLoss (accepted a) (x a) - clippedLoss (accepted a) (y a))|^2 ≤
      (T.card : ℝ) * ∑ a ∈ S, (x a - y a)^2 := by
  classical
  let U := S ∩ T
  have hU : (∑ a ∈ U, (clippedLoss (accepted a) (x a) - clippedLoss (accepted a) (y a))) =
      ∑ a ∈ S, (clippedLoss (accepted a) (x a) - clippedLoss (accepted a) (y a)) := by
    apply Finset.sum_subset (Finset.inter_subset_left : U ⊆ S)
    intro a ha hna
    have hnT : a ∉ T := fun hT => hna (Finset.mem_inter.mpr ⟨ha, hT⟩)
    obtain ⟨hx, hy⟩ := hSupport a ha hnT
    rw [clippedLoss_zero_on_agreement _ _ hx, clippedLoss_zero_on_agreement _ _ hy, sub_zero]
  rw [← hU]
  have hAbs := Finset.abs_sum_le_sum_abs
    (fun a => clippedLoss (accepted a) (x a) - clippedLoss (accepted a) (y a)) U
  have hSum : (∑ a ∈ U, |clippedLoss (accepted a) (x a) - clippedLoss (accepted a) (y a)|) ≤
      ∑ a ∈ U, |x a - y a| :=
    Finset.sum_le_sum fun a _ => clippedLoss_diff_le (accepted a) (x a) (y a)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun a => |x a - y a|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hCS
  calc
    _ ≤ (∑ a ∈ U, |x a - y a|)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 (hAbs.trans hSum)
    _ ≤ (U.card : ℝ) * ∑ a ∈ U, (x a - y a)^2 := hCS
    _ ≤ _ := by
      apply mul_le_mul
      · exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : U ⊆ T)
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.inter_subset_left : U ⊆ S) (fun a _ _ => sq_nonneg _)
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · positivity

end Location

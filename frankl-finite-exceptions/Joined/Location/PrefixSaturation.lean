module

public import Joined.Location.PrefixBudget

@[expose] public section

namespace Location

/-- The budget for the negative part of a monotone signed weight can be
checked on prefixes. The empty prefix uses the nonnegative budget. -/
private theorem negative_weight_prefix_budget {ι : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → ℝ) (A : ℝ) (hw : Monotone w) (hA : 0 ≤ A) :
    (∑ i, max 0 (-w i)) ≤ A ↔
      ∀ j, -(∑ i ∈ Finset.univ.filter (fun i => i ≤ j), w i) ≤ A := by
  classical
  constructor
  · intro h j
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), max 0 (-w i) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
      _ ≤ ∑ i, max 0 (-w i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          le_max_left _ _
      _ ≤ A := h
  · intro h
    let T := Finset.univ.filter (fun i => w i < 0)
    have hsum : (∑ i ∈ T, -w i) = ∑ i, max 0 (-w i) := by
      calc
        _ = ∑ i ∈ T, max 0 (-w i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hneg : w i < 0 := (Finset.mem_filter.mp hi).2
          exact (max_eq_right (neg_nonneg.mpr hneg.le)).symm
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ T)
          intro i _ hi
          have hnonneg : 0 ≤ w i :=
            le_of_not_gt fun hneg => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩)
          exact max_eq_left (neg_nonpos.mpr hnonneg)
    rw [← hsum]
    by_cases hT : T.Nonempty
    · let j := T.max' hT
      have hj : j ∈ T := Finset.max'_mem T hT
      have hprefix : T = Finset.univ.filter (fun i => i ≤ j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun hi => Finset.le_max' T i hi
        · intro hi
          have hjneg : w j < 0 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hw hi).trans_lt hjneg⟩
      rw [hprefix, Finset.sum_neg_distrib]
      exact h j
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]
      exact hA

/-- Both caps in §19.1(2) are equivalent to the prefix inequalities when
the total signed weight is the difference of the two caps. -/
theorem signed_weight_prefix_budgets {ι : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → ℝ) (A B : ℝ) (hw : Monotone w) (hA : 0 ≤ A)
    (htotal : (∑ i, w i) = B - A) :
    ((∑ i, max 0 (-w i)) ≤ A ∧ (∑ i, max 0 (w i)) ≤ B) ↔
      ∀ j, -(∑ i ∈ Finset.univ.filter (fun i => i ≤ j), w i) ≤ A := by
  classical
  have hnegative := negative_weight_prefix_budget w A hw hA
  have hbalance : (∑ i, max 0 (w i)) - (∑ i, max 0 (-w i)) = B - A := by
    rw [← Finset.sum_sub_distrib, ← htotal]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ w i
    · simp [max_eq_right hi, max_eq_left (neg_nonpos.mpr hi)]
    · have hi' := le_of_not_ge hi
      simp [max_eq_left hi', max_eq_right (neg_nonneg.mpr hi')]
  exact ⟨fun h => hnegative.mp h.1, fun h => by
    have hneg := hnegative.mpr h
    exact ⟨hneg, by linarith⟩⟩

private theorem prefix_width_stability (A B x η : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hx : x ∈ Set.Icc 0 1)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hnear : (1 - η) * (A * (1 - x) + B * x) ≤
      2 * Real.sqrt (A * B * (x * (1 - x)))) :
    |x - A / (A + B)| ≤ Real.sqrt (2 * η) * (x + A / (A + B)) := by
  let budget := A * (1 - x) + B * x
  have hbudget : 0 ≤ budget :=
    add_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hx.2)) (mul_nonneg hB.le hx.1)
  have hsq := (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hη₁) hbudget)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))).mpr hnear
  have hgap := prefix_budget_gap A B x hA.le hB.le hx
  have hsqrt : 0 ≤ Real.sqrt (2 * η) := Real.sqrt_nonneg _
  have hdiff : |A * (1 - x) - B * x| ≤ Real.sqrt (2 * η) * budget := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hsqrt hbudget)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * η)]
    have hrem : 0 ≤ η ^ 2 * budget ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    change (A * (1 - x) - B * x) ^ 2 ≤ 2 * η * budget ^ 2
    change ((1 - η) * budget) ^ 2 ≤
      (2 * Real.sqrt (A * B * (x * (1 - x)))) ^ 2 at hsq
    change budget ^ 2 - (2 * Real.sqrt (A * B * (x * (1 - x)))) ^ 2 =
      (A * (1 - x) - B * x) ^ 2 at hgap
    nlinarith only [hsq, hgap, hrem]
  have htotal : 0 < A + B := add_pos hA hB
  have hbudget' : budget ≤ A + (A + B) * x := by
    dsimp [budget]
    nlinarith only [mul_nonneg hA.le hx.1]
  apply (le_of_mul_le_mul_left ?_ htotal)
  calc
    (A + B) * |x - A / (A + B)| = |(A + B) * (x - A / (A + B))| := by
      rw [abs_mul, abs_of_pos htotal]
    _ = |A * (1 - x) - B * x| := by
      rw [← abs_neg (A * (1 - x) - B * x)]
      congr 1
      have hquot : (A + B) * (A / (A + B)) = A := by field_simp
      rw [mul_sub, hquot]
      ring
    _ ≤ Real.sqrt (2 * η) * budget := hdiff
    _ ≤ (A + B) * (Real.sqrt (2 * η) * (x + A / (A + B))) := by
      rw [mul_left_comm (A + B) (Real.sqrt (2 * η)), mul_add (A + B)]
      have hquot : (A + B) * (A / (A + B)) = A := by field_simp
      rw [hquot, add_comm ((A + B) * x)]
      exact mul_le_mul_of_nonneg_left hbudget' hsqrt

/-- The finite saturation step of §19.1(3). The prefix loads are measured
at the arithmetic-geometric mean comparison scale. A payment at the inflated
scale must violate a prefix budget. The witnessing prefix then nearly saturates
both the score comparison and the width comparison. -/
theorem prefix_saturation {ι : Type*} (A B η : ℝ) (x load : ι → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hη : 0 ≤ η) (hη₁ : η < 1)
    (hx : ∀ j, x j ∈ Set.Icc 0 1)
    (hload : ∀ j, load j ≤ 2 * Real.sqrt (A * B * (x j * (1 - x j))))
    (hpayment : ¬ ∀ j, load j / (1 - η) ≤ A * (1 - x j) + B * x j) :
    ∃ j, (1 - η) * (2 * Real.sqrt (A * B * (x j * (1 - x j)))) < load j ∧
      |x j - A / (A + B)| ≤ Real.sqrt (2 * η) * (x j + A / (A + B)) := by
  push Not at hpayment
  obtain ⟨j, hj⟩ := hpayment
  have hgap := (lt_div_iff₀ (sub_pos.mpr hη₁)).mp hj
  rw [mul_comm] at hgap
  have hcompare := prefix_budget A B (x j) hA.le hB.le (hx j)
  exact ⟨j, (mul_le_mul_of_nonneg_left hcompare (sub_nonneg.mpr hη₁.le)).trans_lt hgap,
    prefix_width_stability A B (x j) η hA hB (hx j) hη hη₁.le
      (hgap.le.trans (hload j))⟩

/-- Relative width control remains valid as the optimal prefix fraction
tends to zero. -/
theorem relative_width_of_stability {x x₀ e : ℝ} (hx₀ : 0 < x₀)
    (he : 0 ≤ e) (he₁ : e < 1) (h : |x - x₀| ≤ e * (x + x₀)) :
    |x / x₀ - 1| ≤ (e + e) / (1 - e) := by
  have hscale : |x / x₀ - 1| ≤ e * (x / x₀ + 1) := by
    rw [← div_self hx₀.ne', ← sub_div, abs_div, abs_of_pos hx₀,
      ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hx₀.le
  have hbound : x / x₀ + 1 ≤ |x / x₀ - 1| + (1 + 1) := by
    linarith only [le_abs_self (x / x₀ - 1)]
  apply (le_div_iff₀ (sub_pos.mpr he₁)).mpr
  nlinarith only [hscale.trans (mul_le_mul_of_nonneg_left hbound he)]

/-- The near equality in the score comparison controls the squared
distance to the unit prefix direction. The weight can be the paper's 1/r. -/
theorem unit_score_distance_le {ι : Type*} (S : Finset ι)
    (v e : ι → ℝ) (weight η : ℝ)
    (hv : weight * (∑ i ∈ S, (v i)^2) = 1)
    (he : weight * (∑ i ∈ S, (e i)^2) = 1)
    (hinner : 1 - η ≤ weight * (∑ i ∈ S, v i * e i)) :
    weight * (∑ i ∈ S, (v i - e i)^2) ≤ 2 * η := by
  have hsum : (∑ i ∈ S, (v i - e i)^2) =
      (∑ i ∈ S, (v i)^2) + (∑ i ∈ S, (e i)^2) - 2 * (∑ i ∈ S, v i * e i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, mul_sub, mul_add, hv, he]
  linarith only [hinner, show weight * (2 * ∑ i ∈ S, v i * e i) =
    2 * (weight * ∑ i ∈ S, v i * e i) by ring]

end Location

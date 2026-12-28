module

public import Mathlib.Tactic.FieldSimp
public import Joined.WindowMerge.MergeOrientation

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- At one fixed time, there are the incoming and outgoing probabilities
relative to the two equally weighted time-zero orientations. -/
theorem pair_path_marginal (κ s lo hi : ℝ) (h : lo ≤ hi) :
    (1 - visibleJump κ s hi lo + visibleJump κ s lo hi)/2 =
      (1 - s*κ*(hi-lo))/2 := by
  have hgap : 0 ≤ hi-lo := sub_nonneg.mpr h
  have hgap' : lo-hi ≤ 0 := sub_nonpos.mpr h
  by_cases hs : 0 ≤ s
  · simp only [visibleJump, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs),
      max_eq_left hgap, max_eq_right hgap']
    ring
  · have hs' := (lt_of_not_ge hs).le
    simp only [visibleJump, max_eq_right hs', max_eq_left (neg_nonneg.mpr hs'),
      max_eq_left hgap, max_eq_right hgap']
    ring

/-- The mean of the conditional backward score change on one pair in
§12.4(b). The low orientation is observed with mass (1+cΔ)/2. -/
theorem backward_pair_mean (c Δ : ℝ) (hc : 0 ≤ c) (hΔ : 0 ≤ Δ) :
    (1+c*Δ)/2 * (c*Δ^2 / (1+c*Δ)) = c/2 * Δ^2 := by
  have hd : 0 < 1+c*Δ := by positivity
  field_simp

/-- Its raw second moment bounds the variance contribution. -/
theorem backward_pair_second_moment (c Δ : ℝ) (hc : 0 ≤ c) (hΔ : 0 ≤ Δ) :
    (1+c*Δ)/2 * (c*Δ^2 / (1+c*Δ))^2 ≤ (c^2 * Δ^4)/2 := by
  have hd : 0 < 1+c*Δ := by positivity
  calc
    _ = (c^2 * Δ^4)/2 / (1+c*Δ) := by field_simp
    _ ≤ _ := div_le_self (by positivity) (by linarith [mul_nonneg hc hΔ])

/-- The conditional mean at a later time of the one-mark compensator in
§12.4(c), given that the mark has not appeared by the earlier time. -/
theorem one_mark_compensator (κ s t : ℝ) (hκ : 0 ≤ κ) (hst : s ≤ t) (ht : κ*t < 1) :
    let survive := (1-κ*t)/(1-κ*s)
    0 ≤ survive ∧ survive ≤ 1 ∧
      (1-survive) + survive*(1-1/(1-κ*t)) = 1-1/(1-κ*s) := by
  dsimp only
  have hts := mul_le_mul_of_nonneg_left hst hκ
  have hs : 0 < 1-κ*s := by linarith
  have ht' : 0 < 1-κ*t := by linarith
  refine ⟨div_nonneg ht'.le hs.le, (div_le_iff₀ hs).2 (by linarith), ?_⟩
  field_simp
  ring

/-- The one-sided path translation error is the sum of the random drift
error and the two weighted compensator sums in §12.4(c). -/
theorem translation_compensator_decomposition {ι : Type*} (S : Finset ι)
    (kg gap jump : ι → ℝ) (t : ℝ) (ht : ∀ i ∈ S, kg i*t < 1) :
    let M (i : ι) := (jump i-kg i*t)/(1-kg i*t)
    (∑ i ∈ S, gap i*jump i)-t =
      t*((∑ i ∈ S, kg i*gap i)-1) + (∑ i ∈ S, gap i*M i) -
        t*(∑ i ∈ S, kg i*gap i*M i) := by
  dsimp only
  have he (i : ι) (hi : i ∈ S) :
      gap i*jump i = t*(kg i*gap i) + gap i*((jump i-kg i*t)/(1-kg i*t)) -
        t*(kg i*gap i*((jump i-kg i*t)/(1-kg i*t))) := by
    have hn : 1-kg i*t ≠ 0 := (sub_pos.mpr (ht i hi)).ne'
    field_simp [hn, show 1-t*kg i ≠ 0 by simpa [mul_comm] using hn]
    ring
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end
end WindowMerge

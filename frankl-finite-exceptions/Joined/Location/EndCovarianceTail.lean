module

public import Joined.Location.ClipGain

@[expose] public section

namespace Location

open Finset

/-- Trimming the rank covariance to a central band costs only the two
tail moments of the centered rank. -/
theorem rank_covariance_tail (S band : Finset ℕ) (p W : ℕ → ℝ) (μ : ℝ)
    (hp : ∀ j ∈ S, 0 ≤ p j) (hp₁ : ∑ j ∈ S, p j = 1)
    (hW : ∀ j ∈ S, 0 ≤ W j ∧ W j ≤ 1) :
    (∑ i ∈ S, ∑ j ∈ S, if i ∈ band ∧ j ∈ band then 0 else
      p i*p j*(W i-W j)*((i:ℝ)-j)) ≤
    2 * ((∑ j ∈ S \ band, p j*|(j:ℝ)-μ|) +
      (∑ j ∈ S \ band, p j)*(∑ j ∈ S, p j*|(j:ℝ)-μ|)) := by
  let bad (j : ℕ) : ℝ := if j ∈ band then 0 else 1
  let D (j : ℕ) := |(j:ℝ)-μ|
  have h (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) :
      (if i ∈ band ∧ j ∈ band then 0 else
        p i*p j*(W i-W j)*((i:ℝ)-j)) ≤
        p i*p j*((bad i+bad j)*(D i+D j)) := by
    have hp' := mul_nonneg (hp i hi) (hp j hj)
    have hW' : |W i-W j| ≤ 1 := abs_le.mpr ⟨by linarith [(hW i hi).1,(hW j hj).2],
      by linarith [(hW i hi).2,(hW j hj).1]⟩
    have hD : |(i:ℝ)-j| ≤ D i+D j := by
      unfold D
      simpa only [abs_sub_comm μ (j:ℝ)] using abs_sub_le (i:ℝ) μ (j:ℝ)
    have hD' : 0 ≤ D i+D j := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hterm : (W i-W j)*((i:ℝ)-j) ≤ D i+D j := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hW' hD (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    by_cases hband : i ∈ band ∧ j ∈ band
    · rw [ite_eq_left hband]
      dsimp [bad]
      rw [ite_eq_left hband.1,ite_eq_left hband.2]
      simp
    · rw [ite_eq_right hband, mul_assoc (p i*p j)]
      apply mul_le_mul_of_nonneg_left _ hp'
      have hsum : 1 ≤ bad i+bad j := by
        by_cases hi' : i ∈ band <;> by_cases hj' : j ∈ band <;>
          simp_all [bad]
      exact hterm.trans (le_mul_of_one_le_left hD' hsum)
  have hSum : (∑ i ∈ S, ∑ j ∈ S, p i*p j*((bad i+bad j)*(D i+D j))) =
      2 * ((∑ j ∈ S, p j*bad j*D j) +
        (∑ j ∈ S, p j*bad j)*(∑ j ∈ S, p j*D j)) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ((p i*bad i*D i)*p j + (p i*bad i)*(p j*D j) +
        (p i*D i)*(p j*bad j) + p i*(p j*bad j*D j)) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [sum_add_distrib,← mul_sum,← sum_mul,hp₁,mul_one,one_mul]
        ring
  have hb₁ : (∑ j ∈ S, p j*bad j*D j) = ∑ j ∈ S \ band, p j*D j := by
    unfold bad
    rw [← filter_notMem_eq_sdiff, sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ band <;> simp [h]
  have hb₂ : (∑ j ∈ S, p j*bad j) = ∑ j ∈ S \ band, p j := by
    unfold bad
    rw [← filter_notMem_eq_sdiff,sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ band <;> simp [h]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => h i j hi hj).trans_eq ?_
  rw [hSum,hb₁,hb₂]

end Location

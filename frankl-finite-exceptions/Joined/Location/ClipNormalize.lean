module

public import Mathlib.Analysis.MeanInequalities
public import Joined.Location.ClipScores
public import Joined.Location.EmbeddingMoment

@[expose] public section

namespace Location

open Finset

theorem weighted_norm_gap {α : Type*} (M : Finset α) (v w : α → ℝ)
    (p : ℝ) (hp : 0 ≤ p) :
    (√(p * ∑ x ∈ M, v x^2) - √(p * ∑ x ∈ M, w x^2))^2 ≤
      p * ∑ x ∈ M, (v x-w x)^2 := by
  let A : ℝ := ∑ x ∈ M, v x^2
  let B : ℝ := ∑ x ∈ M, w x^2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have h := sum_mul_sq_le_sq_mul_sq M v w
  change (∑ x ∈ M, v x*w x)^2 ≤ A*B at h
  have hC : ∑ x ∈ M, v x*w x ≤ √A*√B := by
    refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
    rw [sq_abs,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
    exact h
  change (√(p*A)-√(p*B))^2 ≤ _
  rw [Real.sqrt_mul hp,Real.sqrt_mul hp, ← mul_sub, mul_pow, Real.sq_sqrt hp]
  apply mul_le_mul_of_nonneg_left _ hp
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc (2:ℝ),← mul_sum]
  change (√A)^2 - 2*(√A*√B) + (√B)^2 ≤ A - 2*(∑ x ∈ M, v x*w x)+B
  rw [Real.sq_sqrt hA,Real.sq_sqrt hB]
  linarith only [hC]

/-- Recentring and normalizing the clipped score costs at most four
times the squared size of the original clipping change. -/
theorem normalized_clip_close {α : Type*} (M : Finset α) (v w : α → ℝ)
    (p E : ℝ) (hp : 0 < p) (hE : E < 1)
    (hv : p*∑ x ∈ M, v x^2 = 1)
    (herr : p*∑ x ∈ M, (w x-v x)^2 ≤ E) :
    let σ := √(p*∑ x ∈ M, w x^2)
    0 < σ ∧
      p * ∑ x ∈ M, (w x / σ)^2 = 1 ∧
      p * ∑ x ∈ M, (w x / σ - v x)^2 ≤ 4*E := by
  intro σ
  have hs₂ : σ^2 = p*∑ x ∈ M, w x^2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ σ := Real.sqrt_nonneg _
  have hgap := weighted_norm_gap M w v p hp.le
  rw [hv,Real.sqrt_one] at hgap
  have hσ : 0 < σ := by
    by_contra! h
    have he := le_antisymm h hs
    change (σ-1)^2 ≤ _ at hgap
    rw [he] at hgap
    nlinarith only [hgap,herr,hE]
  refine ⟨hσ,?_,?_⟩
  · rw [show (∑ x ∈ M, (w x/σ)^2) = (∑ x ∈ M, w x^2)/σ^2 by simp_rw [div_pow,← sum_div],
      ← mul_div_assoc,← hs₂,div_self (pow_ne_zero _ hσ.ne')]
  · have hdiff : p * ∑ x ∈ M, (w x / σ - w x)^2 = (1-σ)^2 := by
      calc
        _ = p * ∑ x ∈ M, ((1/σ-1)^2*(w x)^2) := by
          congr 1
          apply sum_congr rfl
          intro x _
          ring
        _ = (1/σ-1)^2 * σ^2 := by rw [← mul_sum,mul_left_comm,hs₂]
        _ = _ := by field_simp
    calc
      _ ≤ p*(∑ x ∈ M, 2*((w x/σ-w x)^2+(w x-v x)^2)) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (w x/σ-w x-(w x-v x))]
      _ = 2*((1-σ)^2+p*∑ x ∈ M, (w x-v x)^2) := by
        rw [← mul_sum,sum_add_distrib,mul_left_comm,mul_add,hdiff]
      _ ≤ _ := by
        change (σ-1)^2 ≤ _ at hgap
        nlinarith only [hgap,herr]

end Location

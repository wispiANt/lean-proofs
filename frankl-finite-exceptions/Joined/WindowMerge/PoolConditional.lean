module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Conditional averaging cannot increase squared density in a finite experiment.
A fiber of mass zero contributes zero. -/
theorem conditional_density_square {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
    (obs : Ω → B) (w f : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let mass (b : B) := ∑ i, if obs i = b then w i else 0
    let num (b : B) := ∑ i, if obs i = b then w i * f i else 0
    (∑ b, mass b * (num b / mass b)^2) ≤ ∑ i, w i * (f i)^2 := by
  classical
  dsimp only
  have hf (b : B) :
      (∑ i, if obs i = b then w i else 0) *
          ((∑ i, if obs i = b then w i * f i else 0) /
            (∑ i, if obs i = b then w i else 0))^2 ≤
        ∑ i, if obs i = b then w i * (f i)^2 else 0 := by
    let u i := if obs i = b then w i else 0
    let v i := if obs i = b then w i * f i else 0
    let q i := if obs i = b then w i * (f i)^2 else 0
    have hu (i) : 0 ≤ u i := by dsimp [u]; split <;> first | exact hw i | rfl
    have hq (i) : 0 ≤ q i := by dsimp [q]; split <;> first | exact mul_nonneg (hw i) (sq_nonneg _) | rfl
    have hsq (i) : v i ^ 2 ≤ u i * q i := by
      by_cases hi : obs i = b
      · simp only [u, v, q, hi, ite_true, mul_pow]
        rw [pow_two (w i), mul_assoc]
      · simp [u, v, q, hi]
    change (∑ i, u i) * ((∑ i, v i)/(∑ i, u i))^2 ≤ ∑ i, q i
    rcases (Finset.sum_nonneg (fun i _ => hu i)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact Finset.sum_nonneg fun i _ => hq i
    · have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun i _ => hu i) (fun i _ => hq i) (fun i _ => hsq i)
      have he : (∑ i, u i) * ((∑ i, v i)/(∑ i, u i))^2 = ((∑ i, v i)^2)/(∑ i, u i) := by
        field_simp
      rw [he, div_le_iff₀ hpos]
      simpa [mul_comm] using H
  refine (Finset.sum_le_sum (fun b _ => hf b)).trans_eq ?_
  rw [Finset.sum_comm]
  simp

end

end WindowMerge

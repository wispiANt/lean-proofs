module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- The conditional first-stop sampling variance converts a
replacement of the next-label law into the square-root loss used
in §24.3(1). The aggregate test discrepancy is between zero and one. -/
theorem first_stop_replacement_of_sampling_variance
    {Ω : Type*} [Fintype Ω] (w A' B : Ω → ℝ) (A k : ℝ) (hk : 0 < k) (hA : 0 ≤ A)
    (hw : ∀ x, 0 ≤ w x) (hB : ∀ x, B x ∈ Set.Icc 0 1)
    (hVar : ∑ x, w x * (A' x - A)^2 ≤ A / k) :
    A * (∑ x, w x * B x) ≤ (∑ x, w x * A' x * B x) +
      Real.sqrt (A * (∑ x, w x * B x)) / Real.sqrt k := by
  let f x := Real.sqrt (w x) * (A - A' x)
  let g x := Real.sqrt (w x) * B x
  let d := A * (∑ x, w x * B x) - ∑ x, w x * A' x * B x
  have hd : ∑ x, f x * g x = d := by
    unfold d
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    calc
      _ = (Real.sqrt (w x))^2 * ((A - A' x) * B x) := by dsimp [f,g]; ring
      _ = _ := by rw [Real.sq_sqrt (hw x)]; ring
  have hf : (∑ x, (f x)^2) ≤ A / k := by
    refine le_trans (le_of_eq ?_) hVar
    apply sum_congr rfl
    intro x _
    rw [show (f x)^2 = (Real.sqrt (w x))^2 * (A - A' x)^2 by
      dsimp [f]; ring,Real.sq_sqrt (hw x)]
    ring
  have hg : (∑ x, (g x)^2) ≤ ∑ x, w x * B x := by
    apply sum_le_sum
    intro x _
    rw [show (g x)^2 = (Real.sqrt (w x))^2 * (B x)^2 by
      dsimp [g]; ring,Real.sq_sqrt (hw x)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(hB x).1,(hB x).2]) (hw x)
  have hBs : 0 ≤ ∑ x, w x * B x := sum_nonneg fun x _ => mul_nonneg (hw x) (hB x).1
  have H := sum_mul_sq_le_sq_mul_sq univ f g
  rw [hd] at H
  have H' := H.trans (mul_le_mul hf hg (sum_nonneg fun x _ => sq_nonneg _) (div_nonneg hA hk.le))
  have hBound : 0 ≤ Real.sqrt (A * (∑ x, w x * B x)) / Real.sqrt k := by positivity
  have he : (Real.sqrt (A * (∑ x, w x * B x)) / Real.sqrt k)^2 =
      A / k * (∑ x, w x * B x) := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg hA hBs), Real.sq_sqrt hk.le]
    ring
  rw [← he] at H'
  have hAbs := (sq_le_sq₀ (abs_nonneg d) hBound).mp (by simpa only [sq_abs] using H')
  have hFinal := (le_abs_self d).trans hAbs
  dsimp [d] at hFinal
  linarith only [hFinal]

end WindowRanks

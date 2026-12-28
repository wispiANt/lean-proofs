module

public import Joined.Location.SplitScoreTail

@[expose] public section

namespace Location

open Finset LastTools

/-- At a signed offset sufficiently far from the centered cutoff, a
different sign requires a deviation at least the stipulated level. -/
theorem rank_sign_requires_deviation (j : ℤ) (μ x t : ℝ)
    (_ht : 0 ≤ t) (hμ : t ≤ |μ|)
    (hneg : j ≤ 0 → 0 ≤ μ) (hpos : 0 < j → μ ≤ 0) :
    |(if 0 ≤ μ+x then (1:ℝ) else 0)-(if j ≤ 0 then 1 else 0)| ≤
      if t ≤ |x| then 1 else 0 := by
  by_cases hj : j ≤ 0
  · simp only [hj,ite_true]
    by_cases h : 0 ≤ μ+x
    · simp [h]
      split <;> norm_num
    · simp only [ite_eq_right h,zero_sub,abs_neg,abs_one]
      rw [ite_eq_left]
      have hp : 0 ≤ μ := hneg hj
      rw [abs_of_nonneg hp] at hμ
      exact hμ.trans (by
        rw [abs_of_nonpos (by linarith only [h,hp])]
        linarith only [h])
  · simp only [hj,ite_false,sub_zero]
    by_cases h : 0 ≤ μ+x
    · simp only [ite_eq_left h,abs_one]
      rw [ite_eq_left]
      have hn : μ ≤ 0 := hpos (lt_of_not_ge hj)
      rw [abs_of_nonpos hn] at hμ
      exact hμ.trans (by
        rw [abs_of_nonneg (by linarith only [h,hn])]
        linarith only [h])
    · simp [h]
      split <;> norm_num

/-- Conditional sign discrepancy for a two-part centered score at a
rank whose conditional mean has the block sign. -/
theorem split_score_rank_disagreement {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (N : Finset β) (k l : ℕ) (hk : k ≤ M.card) (hl : l ≤ N.card)
    (u : α → ℝ) (v : β → ℝ) (hu : ∑ x ∈ M, u x = 0) (hv : ∑ x ∈ N, v x = 0)
    (B C t μ : ℝ) (hB : ∀ x ∈ M, |u x| ≤ B) (hC : ∀ x ∈ N, |v x| ≤ C)
    (_ht : 0 ≤ t) (hμ : t ≤ |μ|) (j : ℤ)
    (hneg : j ≤ 0 → 0 ≤ μ) (hpos : 0 < j → μ ≤ 0) :
    let U := (k:ℝ)/M.card*∑ x ∈ M, (u x)^2
    let V := (l:ℝ)/N.card*∑ x ∈ N, (v x)^2
    smean M k (fun X => smean N l (fun Y =>
      |(if 0 ≤ μ+((∑ x ∈ X, u x)+(∑ y ∈ Y, v y)) then (1:ℝ) else 0)-
        (if j ≤ 0 then 1 else 0)|)) ≤
      2*Real.exp (-(1/4:ℝ)*min ((t/2)^2/U) ((t/2)/B)) +
      2*Real.exp (-(1/4:ℝ)*min ((t/2)^2/V) ((t/2)/C)) := by
  intro U V
  refine le_trans ?_ (Window.Location.split_score_bernstein M N k l hk hl u v hu hv B C t hB hC _ht)
  apply smean_mono
  intro X _ _
  apply smean_mono
  intro Y _ _
  exact rank_sign_requires_deviation j μ _ t _ht hμ hneg hpos

end Location

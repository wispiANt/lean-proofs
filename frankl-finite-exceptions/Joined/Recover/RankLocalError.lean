module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Joined.Recover.RankSlope

@[expose] public section

namespace Window.Recover

private theorem abs_log_add_small {x : ℝ} (h : |x| ≤ 1/2) :
    |Real.log (1+x)| ≤ 2*|x| := by
  have h' : |-x| < 1 := by rw [abs_neg]; linarith
  have hh := Real.abs_log_sub_add_sum_range_le h' 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,pow_one,abs_neg,sub_neg_eq_add] at hh
  refine hh.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith only [mul_nonneg (abs_nonneg x) (show 0 ≤ 1-2*|x| by linarith)]

/-- A local fixed-width rank ratio differs from the central odds by a
logarithmic error linear in the displacement. -/
theorem rank_log_ratio_error {a : Parameters} (b : Split a) {J : ℤ} {M : ℝ}
    (hM : 0 < M) (hK : M ≤ b.K) (hm : M ≤ (b.m : ℝ)-b.K)
    (hg : M ≤ b.g) (hN : M ≤ (b.N : ℝ)-b.g)
    (hJ : |(J : ℝ)|+1 ≤ M/2) :
    |Real.log (rankRatio b J) - centeredRankSlope b| ≤
      8*(|(J : ℝ)|+1)/M := by
  let j : ℝ := J
  let c₁ : ℝ := (b.m : ℝ)-b.K
  let c₂ : ℝ := b.g
  let c₃ : ℝ := b.K
  let c₄ : ℝ := (b.N : ℝ)-b.g
  have hp₁ : 0 < c₁ := hM.trans_le hm
  have hp₂ : 0 < c₂ := hM.trans_le hg
  have hp₃ : 0 < c₃ := hM.trans_le hK
  have hp₄ : 0 < c₄ := hM.trans_le hN
  let v₁ := -j/c₁
  let v₂ := -j/c₂
  let v₃ := (j+1)/c₃
  let v₄ := (j+1)/c₄
  have hj₁ : |j+1| ≤ |j|+1 := by simpa using abs_add_le j (1 : ℝ)
  have hfrac {v c : ℝ} (hv : |v| ≤ |j|+1) (hc : M ≤ c) :
      |v/c| ≤ (|j|+1)/M := by
    rw [abs_div,abs_of_pos (hM.trans_le hc)]
    exact div_le_div₀ (by positivity) hv hM hc
  have h₁ : |v₁| ≤ (|j|+1)/M := hfrac (by rw [abs_neg]; linarith) hm
  have h₂ : |v₂| ≤ (|j|+1)/M := hfrac (by rw [abs_neg]; linarith) hg
  have h₃ : |v₃| ≤ (|j|+1)/M := hfrac hj₁ hK
  have h₄ : |v₄| ≤ (|j|+1)/M := hfrac hj₁ hN
  have hsmall : (|j|+1)/M ≤ 1/2 := (div_le_iff₀ hM).mpr (by linarith only [hJ] : |j|+1 ≤ 1/2*M)
  have hpos {v : ℝ} (hv : |v| ≤ (|j|+1)/M) : 0 < 1+v := by
    linarith only [hv.trans hsmall,neg_le_abs v]
  have hq : 0 < c₁*c₂/(c₃*c₄) := by positivity
  have he : rankRatio b J = (c₁*c₂/(c₃*c₄))*((1+v₁)*(1+v₂)/((1+v₃)*(1+v₄))) := by
    unfold rankRatio
    change (c₁-j)*(c₂-j)/((c₃+j+1)*(c₄+j+1)) = _
    dsimp [v₁,v₂,v₃,v₄]
    field_simp [hp₁.ne',hp₂.ne',hp₃.ne',hp₄.ne']
    ring
  have hlog : Real.log (rankRatio b J) - centeredRankSlope b =
      (Real.log (1+v₁)+Real.log (1+v₂)) -
        (Real.log (1+v₃)+Real.log (1+v₄)) := by
    rw [he,Real.log_mul hq.ne' (div_pos (mul_pos (hpos h₁) (hpos h₂))
      (mul_pos (hpos h₃) (hpos h₄))).ne',
      Real.log_div (mul_pos (hpos h₁) (hpos h₂)).ne' (mul_pos (hpos h₃) (hpos h₄)).ne',
      Real.log_mul (hpos h₁).ne' (hpos h₂).ne',Real.log_mul (hpos h₃).ne' (hpos h₄).ne']
    change _ + _ - Real.log (c₁*c₂/(c₃*c₄)) = _
    ring
  rw [hlog]
  have H {v : ℝ} (hv : |v| ≤ (|j|+1)/M) :
      |Real.log (1+v)| ≤ 2*((|j|+1)/M) :=
    (abs_log_add_small (hv.trans hsmall)).trans (by linarith only [hv])
  have hr := (abs_sub (Real.log (1+v₁)+Real.log (1+v₂)) (Real.log (1+v₃)+Real.log (1+v₄))).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  change _ ≤ 8*(|j|+1)/M
  exact hr.trans ((add_le_add (add_le_add (H h₁) (H h₂)) (add_le_add (H h₃) (H h₄))).trans_eq (by ring))

end Window.Recover

module

public import Joined.SectionRateReplacement

@[expose] public section

/-! Uniform finite rate estimates for all middle slices with a
retained end type. -/

open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

theorem section_middle_rate_geometry (n d r B j : ℝ)
    (hn : 0 < n) (hd : 0 < d) (hr : 8 ≤ r) (hB : 0 ≤ B) (hj : 0 ≤ j) (hj₄ : j ≤ 4*B)
    (hp₀ : 1/r ≤ d/n) (hp₁ : d/n ≤ (3/2)/r)
    (hEnds : 2*B*r ≤ n/2) (hSize : 32*B ≤ d) :
    let M := n-2*B*r
    let p := d/n
    let a := (d-j)/M
    let σ := Real.sqrt (p*(1-p))
    let σ₀ := Real.sqrt (a*(1-a))
    0 < M ∧ 1/(2*r) ≤ a ∧ a ≤ 2/r ∧ (σ₀-σ)^2*M ≤ 256*B^2/d := by
  intro M p a σ σ₀
  have hr₀ : 0 < r := by linarith
  have hM : 0 < M := by dsimp [M]; linarith only [hn,hEnds]
  have hMn : M ≤ n := sub_le_self _ (by positivity)
  have hpd : 0 < p := div_pos hd hn
  have hp₂ : p ≤ 2/r := hp₁.trans (div_le_div_of_nonneg_right (by norm_num) hr₀.le)
  have hpHalf : p ≤ 1/2 := hp₂.trans ((div_le_iff₀ hr₀).mpr (by linarith))
  have hRate : |a-p| ≤ 8*B/n := middle_sampling_rate_error hn hd hr₀ hB hj hj₄ hp₂ hEnds
  have hSmall : 8*B/n ≤ p/4 := by
    dsimp [p]
    rw [div_div,div_le_div_iff₀ hn (by positivity)]
    nlinarith only [hSize,hn,mul_le_mul_of_nonneg_right hSize hn.le]
  have ha₀ : 1/(2*r) ≤ a := by
    have hp₀' : 1/r ≤ p := hp₀
    have h0 := (abs_le.mp (hRate.trans hSmall)).1
    rw [show 1/(2*r) = (1/r)/2 by field_simp]
    linarith only [hp₀',h0,hpd]
  have ha₂ : a ≤ 2/r := by
    have h1 := (abs_le.mp (hRate.trans hSmall)).2
    have hp₁' : p ≤ 3/2/r := hp₁
    have hh : (5/4:ℝ)*(3/2/r) ≤ 2/r := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hr₀.le
    linarith only [h1,hh,hp₁']
  refine ⟨hM,ha₀,ha₂,?_⟩
  have ha : 0 ≤ a := (by positivity : 0 ≤ 1/(2*r)).trans ha₀
  have haHalf : a ≤ 1/2 := ha₂.trans ((div_le_iff₀ hr₀).mpr (by linarith))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hpd (by linarith))
  have hRel := sampling_scale_ratio_error ha haHalf hpd hpHalf
  change |σ₀/σ-1| ≤ 2*|a-p|/p at hRel
  rw [show σ₀/σ-1 = (σ₀-σ)/σ by field_simp [hσ.ne'],abs_div,abs_of_pos hσ] at hRel
  have hRel' := (div_le_iff₀ hσ).mp hRel
  have hBound : |σ₀-σ| ≤ (16*B/d)*σ := by
    refine hRel'.trans (mul_le_mul_of_nonneg_right ?_ hσ.le)
    apply (div_le_iff₀ hpd).mpr
    have h := mul_le_mul_of_nonneg_left hRate (by norm_num : 0 ≤ (2:ℝ))
    have hh : 2*(8*B/n) = 16*B/d*p := by
      unfold p
      field_simp [hd.ne',hn.ne']
      ring
    rwa [hh] at h
  have hσ₂ : σ^2 ≤ p := by
    unfold σ
    rw [Real.sq_sqrt (mul_nonneg hpd.le (by linarith))]
    exact mul_le_of_le_one_right hpd.le (by linarith)
  have hAbs := pow_le_pow_left₀ (abs_nonneg (σ₀-σ)) hBound 2
  rw [sq_abs,mul_pow] at hAbs
  calc
    _ ≤ (16*B/d)^2 * σ^2 * M := mul_le_mul_of_nonneg_right hAbs hM.le
    _ ≤ (16*B/d)^2 * p * n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hσ₂ (sq_nonneg _)) hMn hM.le
        (mul_nonneg (sq_nonneg _) hpd.le)
    _ = _ := by
      unfold p
      field_simp [hn.ne',hd.ne']
      ring

end Diffuse

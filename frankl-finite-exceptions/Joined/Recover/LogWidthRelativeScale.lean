module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Joined.Recover.LogWidthCombine

@[expose] public section

namespace Window.Recover

/-- Simplify the enlarged-section and coupling losses to the advertised
quarter-power relative scale. -/
theorem log_width_quarter_scale {β Z Φ b f B F distance : ℝ}
    (hβ : 0 < β) (hZ : 0 < Z) (hΦ : 0 ≤ Φ) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hRadius : β^(3/4 : ℝ)*Z ≤ 1)
    (hb : b ≤ B*β*Z*(1+Z)*Φ) (hf : f ≤ F*β*Z*(1+Z)*Φ)
    (hDist : distance ≤ (40/(β^(3/4 : ℝ)*Z)+6)*b+
      (40/(β^(3/4 : ℝ)*Z)+4)*f) :
    distance ≤ (46*B+44*F)*β^(1/4 : ℝ)*(1+Z)*Φ := by
  let δ := β^(3/4 : ℝ)
  let q := β^(1/4 : ℝ)
  let S := (1+Z)*Φ
  have hδ : 0 < δ := Real.rpow_pos_of_pos hβ _
  have hq : 0 < q := Real.rpow_pos_of_pos hβ _
  have hS : 0 ≤ S := by positivity
  have hP : δ*q=β := by
    rw [show δ*q=β^(3/4 : ℝ)*β^(1/4 : ℝ) from rfl,← Real.rpow_add hβ,
      show (3/4 : ℝ)+1/4=1 by norm_num,Real.rpow_one]
  have hDen : 0 < δ*Z := mul_pos hδ hZ
  have hScale : β*Z ≤ q := by
    have h := mul_le_mul_of_nonneg_left hRadius hq.le
    change q*(δ*Z) ≤ q*1 at h
    rwa [← mul_assoc,mul_comm q δ,hP,mul_one] at h
  have hCancel : (40/(δ*Z))*(β*Z) = 40*q := by
    rw [← hP]
    field_simp [hδ.ne',hZ.ne'] <;> ring
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 40/(δ*Z)+6 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hf (show 0 ≤ 40/(δ*Z)+4 by positivity)
  have hMain : (40/(δ*Z)+6)*(β*Z) ≤ 46*q := by
    rw [add_mul,hCancel]
    linarith only [hScale]
  have hOther : (40/(δ*Z)+4)*(β*Z) ≤ 44*q := by
    rw [add_mul,hCancel]
    linarith only [hScale]
  have h3 := mul_le_mul_of_nonneg_left hMain (show 0 ≤ B*S by positivity)
  have h4 := mul_le_mul_of_nonneg_left hOther (show 0 ≤ F*S by positivity)
  change distance ≤ (40/(δ*Z)+6)*b+(40/(δ*Z)+4)*f at hDist
  dsimp only [S] at h3 h4 ⊢
  nlinarith only [hDist,h1,h2,h3,h4]

end Window.Recover

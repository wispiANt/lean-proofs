module

public import FranklWangUniform.Endpoint

@[expose] public section

namespace FranklWangUniform

/-- The last rational identity in the double-section surplus. Variables here are rational to keep
the algebra separate from the finite counting that produces the inequality. -/
theorem surplus_slack_identity {l h d q : ℚ}
    (hd : d = l + h) (hq : q = d + l)
    (hd0 : d ≠ 0) (hq0 : q ≠ 0) (hq1 : q + 1 ≠ 0) (hq2 : q + 2 ≠ 0)
    (hl0 : l ≠ 0) (hl1 : l + 1 ≠ 0) (hl2 : l + 2 ≠ 0) :
    2 * l / q - d * (d - 1) / (q * (q + 1)) -
      ((2 - h * (h - 1) / (l * (l + 1)) + 1 / (l + 1)
         - l * (l + 2) / (d * (l + 1))) *
        ((l + 1) * l / ((q + 1) * q) * (1 + (1/4) * l / (l + 2))) +
      (l * (q + 2) / (d * (l + 1))) *
        ((l + 2) * (l + 1) * l / ((q + 2) * (q + 1) * q) * (1 + (9/10) * l / (l + 2)))) =
    l * (5 * h^3 + 5 * h^2 * (l - 1) + 10 * h * l * (l + 2) - 3 * l^3 - l^2) /
      (20 * d * q * (l + 2) * (q + 1)) := by
  field_simp
  rw [hq, hd]
  ring

def surplusNumerator (l h : ℚ) : ℚ :=
  5 * h^3 + 5 * h^2 * (l - 1) + 10 * h * l * (l + 2) - 3 * l^3 - l^2

theorem surplus_numerator_pos {l h : ℚ} (hl : 1 ≤ l) (hh : 7 * l / 25 ≤ h) :
    0 < surplusNumerator l h := by
  let b := 7 * l / 25
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' : b ≤ h := hh
  have h2 := pow_le_pow_left₀ hb hb' 2
  have h3 := pow_le_pow_left₀ hb hb' 3
  have hL : 0 ≤ l - 1 := sub_nonneg.mpr hl
  have hs : surplusNumerator l b ≤ surplusNumerator l h := by
    unfold surplusNumerator
    have h₁ := mul_le_mul_of_nonneg_right h2 hL
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ l))
      (by positivity : 0 ≤ l + 2)
    linarith only [h₁, h₂, h3]
  have he : surplusNumerator l b = (943 / 3125) * l^3 + (526 / 125) * l^2 := by
    dsimp [surplusNumerator, b]
    ring
  rw [he] at hs
  exact (by positivity : 0 < (943 / 3125) * l^3 + (526 / 125) * l^2).trans_le hs

end FranklWangUniform

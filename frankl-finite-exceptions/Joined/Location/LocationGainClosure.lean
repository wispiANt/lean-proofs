module

public import Joined.Location.LocationFirstClip
public import Joined.Location.PaymentCubics

@[expose] public section

namespace Window.Location

open Filter

/-- Combining the two clip inequalities eliminates the cubics and
forces the capped gain onto the benchmark scale. -/
theorem location_gain_of_clip_balance {Y B z A Q : ℕ → ℝ} (c κ C : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (hC : 0 < C)
    (hB : ∀ᶠ i in atTop, B i = Y i+z i ∧ 0 ≤ Y i ∧ 0 < z i)
    (hQ : ∀ᶠ i in atTop, Q i ≤ C*A i)
    (hUpper : ∀ δ > 0, ∀ᶠ i in atTop, c*Y i ≤ Q i+2*z i+δ*B i)
    (hLower : ∀ δ > 0, ∀ᶠ i in atTop, Q i+κ*A i-δ*B i ≤ c*Y i) :
    BigO Y z := by
  let δ := c/(2*(1+2*C/κ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hId : δ*(1+2*C/κ) = c/2 := by unfold δ; field_simp
  refine ⟨(2*(2+2*C/κ)+c)/c,by positivity,?_⟩
  filter_upwards [hB,hQ,hUpper δ hδ,hLower δ hδ] with i hi hq hu hl
  obtain ⟨hE,hy,hz⟩ := hi
  have hA : κ*A i ≤ 2*z i+2*δ*B i := by linarith only [hu,hl]
  have hCA := (mul_le_mul_of_nonneg_left hA (show 0 ≤ C/κ by positivity))
  rw [show C/κ*(κ*A i) = C*A i by field_simp] at hCA
  have hI : c*Y i ≤ (2+2*C/κ)*z i+(c/2)*B i := by
    calc
      _ ≤ C/κ*(2*z i+2*δ*B i)+2*z i+δ*B i := by linarith only [hu,hq,hCA]
      _ = _ := by rw [← hId]; ring
  rw [hE] at hI
  rw [abs_of_nonneg hy,abs_of_pos hz]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  nlinarith only [hI]

end Window.Location

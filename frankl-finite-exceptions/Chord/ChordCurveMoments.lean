module

public import Chord.ChordCurveStrictDifferential

@[expose] public section

/-! Moment integrability on both sides of the finite curve. -/

open Set MeasureTheory Real

namespace Chord.AnalyticKernel

theorem integrableOn_curveWeight_power_of_exponential {d : ℕ} {m δ V θ σ : ℝ}
    (hV : 0 ≤ V) (hθ : 0 < θ)
    (hI : IntegrableOn (fun a => exp (θ*a)*curveWeight d m δ V (σ*a)) (Ioi 0))
    (k : ℕ) :
    IntegrableOn (fun a => a^k*curveWeight d m δ V (σ*a)) (Ioi 0) := by
  let C := (k.factorial : ℝ)/θ^k
  have hC : 0 < C := div_pos (Nat.cast_pos.mpr k.factorial_pos) (pow_pos hθ k)
  have hCont : Continuous (fun a : ℝ => a^k*curveWeight d m δ V (σ*a)) :=
    (continuous_id.pow k).mul ((continuous_curveWeight_arg d m δ hV).comp
      (continuous_const.mul continuous_id))
  apply (hI.const_mul C).mono' hCont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
  have hT := (curveWeight_pos d m δ (σ*a) hV).le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha.le k) hT)]
  have hp := Real.pow_div_factorial_le_exp (θ*a) (mul_nonneg hθ.le ha.le) k
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hh := (div_le_iff₀ hk).mp hp
  rw [mul_pow] at hh
  have h₁ : a^k ≤ C*exp (θ*a) := by
    unfold C
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hθ k)).mpr
    simpa only [mul_comm (a^k),mul_comm (↑k.factorial : ℝ)] using hh
  exact (mul_le_mul_of_nonneg_right h₁ hT).trans_eq (by ring)

theorem integrableOn_curveWeight_power {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) (k : ℕ) :
    IntegrableOn (fun a => a^k*curveWeight d p.1 p.2.1 p.2.2 (σ*a)) (Ioi 0) := by
  rcases hp with ⟨hm,hδ,hV⟩
  let θ := min (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)/2
  have hp₁ : 0 < p.2.1+(d : ℝ)*(1-p.1) := by linarith only [hδ.1]
  have hp₂ : 0 < 1+(d : ℝ)*p.1-p.2.1 := sub_pos.mpr hδ.2
  have hθ : 0 < θ := div_pos (lt_min hp₁ hp₂) (by norm_num)
  have hVd : 0 < p.2.2/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  apply integrableOn_curveWeight_power_of_exponential hV.le hθ _ k
  have h := abs_eq_abs.mp (show |σ| = |(1 : ℝ)| by simpa only [abs_one] using hσ)
  rcases h with rfl | rfl
  · simp only [one_mul]
    apply integrableOn_curveWeight_pos_exponential_moment hm.2 hVd
    have he := min_le_left (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)
    unfold θ
    linarith only [he,hp₁]
  · simp only [neg_one_mul]
    apply integrableOn_curveWeight_neg_exponential_moment hm.1 hVd
    have he := min_le_right (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)
    unfold θ
    linarith only [he,hp₂]

end Chord.AnalyticKernel

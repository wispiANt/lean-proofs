module

public import Joined.Recover.WidthTails

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- A finite exponential tail estimate with the inverse-square prefactor
that arises from summing ratios close to one. -/
theorem width_exponential_absorption {x c L : ℝ} (hx : 0 < x) (_hc : 0 < c)
    (h : 3*Real.log (1/x) ≤ c*x*L) :
    Real.exp (-c*x*L)/x^2 ≤ x := by
  have h' := Real.exp_le_exp.mpr (show -c*x*L ≤ -(3*Real.log (1/x)) by linarith)
  have he : Real.exp (-(3*Real.log (1/x))) = x^3 := by
    rw [Real.exp_neg, show (3 : ℝ) * Real.log (1/x) = ((3 : ℕ) : ℝ)*Real.log (1/x) by norm_num,
      Real.exp_nat_mul,Real.exp_log (by positivity)]
    field_simp [hx.ne']
  rw [he] at h'
  exact (div_le_iff₀ (sq_pos_of_pos hx)).mpr (by simpa only [pow_succ,mul_comm] using h')

/-- The last factor in the geometric sum retains its order as the
per-step contraction tends to one. -/
theorem width_exp_denominator {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x/2 ≤ 1-Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have hp : 0 < Real.exp x := Real.exp_pos _
  have h₁ : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₂ : x/2 ≤ 1-1/(1+x) := by
    have h₃ : 1-1/(1+x) = x/(1+x) := by field_simp; ring
    rw [h₃,le_div_iff₀ (by linarith)]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]
  linarith only [h₁,h₂]

/-- Once the logarithmic large-deviation condition holds, the exponential
tail in §10.2 tends to zero with room for its geometric prefactor. -/
theorem width_exponential_tendsto {x L : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : Tendsto x atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 < x i)
    (h : Tendsto (fun i => L i*x i/Real.log (1/x i)) atTop atTop) :
    Tendsto (fun i => Real.exp (-c*x i*L i)/(x i)^2) atTop (𝓝 0) := by
  have hsmall := hx.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hbig := h.eventually (eventually_ge_atTop (3/c))
  have hle : ∀ᶠ i in atTop, Real.exp (-c*x i*L i)/(x i)^2 ≤ x i := by
    filter_upwards [hp,hsmall,hbig] with i hpi hsi hbi
    have hlog : 0 < Real.log (1/x i) := Real.log_pos (by rwa [lt_div_iff₀ hpi,one_mul])
    have hh := (le_div_iff₀ hlog).mp hbi
    have hhh := mul_le_mul_of_nonneg_right hh hc.le
    have he : 3/c*Real.log (1/x i)*c = 3*Real.log (1/x i) := by field_simp [hc.ne']
    rw [he] at hhh
    exact width_exponential_absorption hpi hc (by linarith only [hhh])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hx (Eventually.of_forall (fun i => by positivity)) hle

end Window.Recover

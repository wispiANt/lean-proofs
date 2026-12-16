module

public import OrdinaryDiversity.Caps

@[expose] public section

open Finset
namespace FranklWang
variable {ι : Type} {s : Finset ι} {h a : ι → ℝ}
variable {m σ E V H d K r base : ℝ}

/-- The one-point estimate, with allowance d for an increase in the height.
Here a is the centered, scaled extension vector A(aᵢ-δ), and σ*K is the
lower bound on the projection coefficient. The shift V/m may be any upper
bound for the negative parts of a. -/
theorem projected_cap (j : ℕ)
    (hm : 0 < m) (hs : (s.card : ℝ) = m) (hσ : 0 ≤ σ)
    (hr : 0 < r) (hr' : r < 1) (hk : K*(1-r^2) = 1)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hV : 0 ≤ V)
    (hc : ∀ i ∈ s, h i ≤ H+d) (hv : ∀ i ∈ s, -(V/m) ≤ a i)
    (h0 : ∑ i ∈ s, h i = 0) (a0 : ∑ i ∈ s, a i = 0)
    (ineq : E ≤ base - σ*K*(∑ i ∈ s, (h i-a i)^2) + σ*(∑ i ∈ s, (h i)^2)) :
    E + σ*V^2/m ≤ base + σ*(min (2*(H+V/m)*V/(1+r)) (psi j (V/r) (H+V/m))
      + 2*d*(V/r)) := by
  refine (shifted_score hm hs h0 ineq).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (score_upper j hr hr' hk ?_ ?_ ?_ hd ?_) hσ))
  · intro i hi
    linarith [hv i hi]
  · intro i hi
    linarith [hc i hi]
  · positivity
  · rw [sum_add_distrib,a0,sum_const,nsmul_eq_mul,hs,zero_add,mul_div_cancel₀ _ hm.ne']

variable {M P x z B u : ℝ}

/-- The displacement contribution to the base term absorbs the cost of
truncation. The slope test in the replay includes an additional nonnegative
term u, which may be dropped because we keep the original shift V/m. -/
theorem slope_payment (hM : 0 ≤ M) (hp : 0 < P) (hb : 0 < B) (hu : 0 ≤ u)
    (hs : 0 ≤ σ) (hv : 0 ≤ V) (hx : x ≤ z) (_hr : 0 < r)
    (slope : 2*σ*V/P*(1/r+u) ≤ M*(2*x/B-1)) :
    M*(B-z)*z/B + σ*(2*((z-x)/P)*(V/r)) ≤ M*(B-x)*x/B := by
  have weak : 2*σ*V/P*(1/r) ≤ M*(2*x/B-1) :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) (by positivity)) slope
  have pay := mul_le_mul_of_nonneg_right weak (sub_nonneg.mpr hx)
  have rem := div_nonneg (mul_nonneg hM (sq_nonneg (z-x))) hb.le
  simp only [div_eq_mul_inv] at pay rem ⊢
  have h := congrArg (fun t : ℝ => M*(z-x)*t) (mul_inv_cancel₀ hb.ne')
  linarith only [pay,rem,h]

/-- One-point implication at the level of the projected spectral inequality.
Uses a fixed K and V at x, so there is no change of shift inside the interval. -/
theorem one_point (j : ℕ) (hm : 0 < m) (hs : (s.card : ℝ) = m) (hσ : 0 ≤ σ)
    (hr : 0 < r) (hr' : r < 1) (hk : K*(1-r^2) = 1)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hM : 0 ≤ M) (hp : 0 < P) (hb : 0 < B)
    (hu : 0 ≤ u) (hx : x ≤ z)
    (hc : ∀ i ∈ s, h i ≤ H+(z-x)/P) (hv : ∀ i ∈ s, -(V/m) ≤ a i)
    (h0 : ∑ i ∈ s, h i = 0) (a0 : ∑ i ∈ s, a i = 0)
    (ineq : E ≤ M*(B-z)*z/B - σ*K*(∑ i ∈ s, (h i-a i)^2) + σ*(∑ i ∈ s, (h i)^2))
    (slope : 2*σ*V/P*(1/r+u) ≤ M*(2*x/B-1)) :
    E + σ*V^2/m ≤ M*(B-x)*x/B + σ*min (2*(H+V/m)*V/(1+r)) (psi j (V/r) (H+V/m)) := by
  have g := projected_cap j hm hs hσ hr hr' hk hH (div_nonneg (sub_nonneg.mpr hx) hp.le)
    hV hc hv h0 a0 ineq
  linarith only [g,slope_payment hM hp hb hu hσ hV hx hr slope]

theorem shift_decreasing (hx : 0 < x) (h : x ≤ z) (hb : z ≤ B)
    (h2 : B ≤ 2*x) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (B-z)*z/((1-u)*B+u*z) ≤ (B-x)*x/((1-u)*B+u*x) := by
  have hpos : 0 < (1-u)*B+u*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr (h.trans hb))]
  exact div_le_div₀ (mul_nonneg (sub_nonneg.mpr (h.trans hb)) hx.le)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+z-B by linarith)])
    hpos (by nlinarith)

end FranklWang

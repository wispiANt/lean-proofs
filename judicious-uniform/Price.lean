module

public import Balance

@[expose] public section

/-! Scalar estimates from Section 3. Working pointwise avoids a supremum
over a possibly empty domain. -/
noncomputable section
namespace TwoColours

def price (V U X α f : ℝ) : ℝ := (V / (X+f) - U / (α-f)) / (V+U)

/-- A tangent bound for z ↦ z/(1+d*z), including negative z. -/
private lemma tangent {d z K : ℝ} (hd : 0 ≤ d) (hz : 0 < 1+d*z) :
    (1+d*K)^2 * (z/(1+d*z)) ≤ z + d*K^2 := by
  rw [← mul_div_assoc, div_le_iff₀ hz]
  nlinarith only [mul_nonneg hd (sq_nonneg (K-z))]

/-- Equation (transport), with no differentiation or positivity assumption
on the price. This also propagates a zero upper bound. -/
theorem transport {V U X α f g K : ℝ} (hv : 0 < V) (hu : 0 < U)
    (hx : 0 < X+f) (hg : g < α) (hfg : f ≤ g) (hk : 0 ≤ K)
    (h : price V U X α f ≤ K) :
    price V U X α g ≤ K / (1+(g-f)*K) := by
  let d := g-f
  have hd : 0 ≤ d := sub_nonneg.mpr hfg
  have ha : 0 < α-f := by linarith
  have hb : 0 < α-g := by linarith
  have hc : 0 < X+g := by linarith
  have h1 : 1+d*(1/(X+f)) = (X+g)/(X+f) := by unfold d; field_simp; ring
  have h2 : 1+d*(-1/(α-f)) = (α-g)/(α-f) := by unfold d; field_simp; ring
  have l := tangent (K := K) hd (h1.symm ▸ div_pos hc hx : 0 < 1+d*(1/(X+f)))
  have r := tangent (K := K) hd (h2.symm ▸ div_pos hb ha : 0 < 1+d*(-1/(α-f)))
  rw [h1, div_div_div_cancel_right₀ hx.ne'] at l
  rw [h2, div_div_div_cancel_right₀ ha.ne'] at r
  have hs : 0 < V+U := by positivity
  have ht : 0 < 1+d*K := by positivity
  unfold price at *
  rw [div_le_iff₀ hs] at h
  rw [div_le_div_iff₀ hs ht]
  apply (mul_le_mul_iff_right₀ ht).mp
  have hl := mul_le_mul_of_nonneg_left l hv.le
  have hr := mul_le_mul_of_nonneg_left r hu.le
  simp only [mul_add, ← mul_assoc, ← mul_div_assoc, mul_one, mul_neg] at hl hr
  change (1+d*K) * ((V / (X+g) - U / (α-g)) * (1+d*K)) ≤ _
  simp only [div_eq_mul_inv] at hl hr h ⊢
  linarith only [hl,hr,h]

/-- Lemma 7, blue comparison with denominators cleared. -/
theorem cubic_blue {w u : ℝ} (hw : 1 < w) (hu' : u < 1) :
    u * (w^3-1) < (w-1) * (w^3+u+u^2) := by
  have hw' : u < w^2 := by nlinarith
  linarith only [mul_pos (sub_pos.mpr hw)
    (mul_pos (sub_pos.mpr (hu'.trans hw)) (sub_pos.mpr hw'))]

/-- Lemma 7, red comparison. -/
theorem cubic_red {s t M : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t)
    (hm : M ≤ 2/(1+t)^3) :
    s * (t/(1+t) + M*((1+t)^2-1)/2) <
    t * (s/(1-s) + M*(1-(1-s)^2)/2) := by
  have ha : 0 < 1-s := by linarith
  have hb : 0 < 1+t := by positivity
  have hc : (1-s)*(1+t) < (1+t)^3 := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_right (by nlinarith) hb
  have hd : M * ((1-s)*(1+t)) < 2 :=
    (lt_div_iff₀ (by positivity)).mp
      (hm.trans_lt (div_lt_div_of_pos_left (by norm_num) (by positivity) hc))
  field_simp
  linarith only [mul_pos (mul_pos hs ht) (mul_pos (add_pos hs ht) (sub_pos.mpr hd))]


/-- The actual secant expression in Lemma 7 is nonpositive. -/
theorem cubic_price {ρ s t M f : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : ρ*t < 1) (hm : M ≤ 2/(1+t)^3) (hf : 0 ≤ f)
    (ha : f < t/(1+t) + M*((1+t)^2-1)/2) :
    let w := 1+ρ*s
    let u := 1-ρ*t
    price (1-1/w^3) (1/u-1 + 1/w^3*(1-u^2))
      (s/(1-s) + M*(1-(1-s)^2)/2) (t/(1+t) + M*((1+t)^2-1)/2) f ≤ 0 := by
  intro w u
  have hw : 1 < w := by unfold w; simpa using mul_pos hρ hs
  have hw0 : 0 < w := by linarith
  have hu : 0 < u := sub_pos.mpr ht'
  have hu' : u < 1 := sub_lt_self _ (mul_pos hρ ht)
  let V := 1-1/w^3
  let U := 1/u-1 + 1/w^3*(1-u^2)
  have hv : 0 < V := sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < w^3)).mpr (by simpa using one_lt_pow₀ hw (show (3:ℕ) ≠ 0 by decide)))
  have hU : 0 < U := by
    have h1 : 0 < 1/u-1 := sub_pos.mpr ((lt_div_iff₀ hu).mpr (by linarith))
    have h2 : 0 < 1-u^2 := by nlinarith
    unfold U
    positivity
  have hblue : V*t < U*s := by
    have h := cubic_blue hw hu'
    rw [show w-1 = ρ*s by unfold w; ring] at h
    have h' := mul_lt_mul_of_pos_right h ht
    have h'' : u*(w^3-1)*t < (1-u)*s*(w^3+u+u^2) := by
      rw [show 1-u = ρ*t by unfold u; ring]
      linarith only [h']
    unfold V U
    field_simp
    linarith only [h'']
  let X := s/(1-s) + M*(1-(1-s)^2)/2
  let α := t/(1+t) + M*((1+t)^2-1)/2
  have hr : s*α < t*X := cubic_red hs hs' ht hm
  have ha' : 0 < α-f := sub_pos.mpr ha
  have hx : 0 < X := pos_of_mul_pos_right
    ((mul_pos hs (hf.trans_lt ha)).trans hr) ht.le
  have hxf : 0 < X+f := by positivity
  apply div_nonpos_of_nonpos_of_nonneg _ (add_nonneg hv.le hU.le)
  apply sub_nonpos.mpr
  apply (div_le_div_iff₀ hxf ha').mpr
  apply (mul_le_mul_iff_right₀ ht).mp
  change t * (V * (α-f)) ≤ t * (U * (X+f))
  change f < α at ha
  linarith only [mul_lt_mul_of_pos_right hblue (hf.trans_lt ha),
    mul_lt_mul_of_pos_left hr hU, mul_nonneg (mul_pos ht hv).le hf,
    mul_nonneg (mul_pos ht hU).le hf]

end TwoColours

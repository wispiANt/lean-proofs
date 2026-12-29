module
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace Critical

/-- For a zero second shape use the upper endpoint. Mathlib's density
vanishes identically when either shape is zero. -/
def betaTail (a b q : ℝ) :=
  (if b = 0 then 1 else 0) + ∫ x in q..1, betaPDFReal a b x

def F (n : ℕ) (q u : ℝ) := betaTail (u+1) (n-u) q

def rank (n : ℕ) (q : ℝ) := Function.invFunOn (F n q) (Set.Icc (-1) (n : ℝ))

theorem pdf_left_zero (b : ℝ) : betaPDFReal 0 b = 0 := by
  ext x
  simp [betaPDFReal, beta]

theorem pdf_right_zero (a : ℝ) : betaPDFReal a 0 = 0 := by
  ext x
  simp [betaPDFReal, beta]

@[simp] theorem F_bot (n : ℕ) (q : ℝ) : F n q (-1) = 0 := by
  have h : (n : ℝ) + 1 ≠ 0 := by linarith
  simp [F, betaTail, h, pdf_left_zero]

@[simp] theorem F_top (n : ℕ) (q : ℝ) : F n q n = 1 := by
  simp [F, betaTail, pdf_right_zero]

theorem pdf_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (betaPDFReal a b) := by
  rcases ha.eq_or_lt with e|ha
  · rw [← e, pdf_left_zero]; exact integrable_zero _ _ _
  rcases hb.eq_or_lt with e|hb
  · rw [← e, pdf_right_zero]; exact integrable_zero _ _ _
  refine ⟨(stronglyMeasurable_betaPDFReal a b).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · exact Filter.Eventually.of_forall fun x => by
      by_cases h : 0 < x ∧ x < 1
      · exact (betaPDFReal_pos h.1 h.2 ha hb).le
      simp [betaPDFReal, h]
  · change (∫⁻ x, betaPDF a b x) < ⊤
    rw [lintegral_betaPDF_eq_one ha hb]
    exact ENNReal.one_lt_top

def factor (u v : ℝ) := Gamma (u+v+1) / (Gamma (u+1) * Gamma (v+1))

def atom (u v x : ℝ) := factor u v * x^u * (1-x)^v

theorem pdf_parent {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal (u+1) (v+1) x = (u+v+1)*atom u v x := by
  rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), beta, show u+1+(v+1) = u+v+1+1 by ring,
    Gamma_add_one (by linarith : u+v+1 ≠ 0), add_sub_cancel_right, add_sub_cancel_right]
  unfold atom factor
  rw [one_div, inv_div]
  ring

theorem pdf_upper {u v x : ℝ} (hv : 0 ≤ v) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal (u+1) v x = v * atom u v x / (1-x) := by
  rcases hv.eq_or_lt with e|h
  · simp [← e, pdf_right_zero]
  rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), beta, show u+1+v = u+v+1 by ring,
    add_sub_cancel_right, rpow_sub_one (sub_pos.mpr hx.2).ne', one_div, inv_div]
  unfold atom factor
  rw [Gamma_add_one h.ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem pdf_lower {u v x : ℝ} (hu : 0 ≤ u) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal u (v+1) x = u * atom u v x / x := by
  rcases hu.eq_or_lt with e|h
  · simp [← e, pdf_left_zero]
  rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), beta, show u+(v+1) = u+v+1 by ring,
    add_sub_cancel_right, rpow_sub_one hx.1.ne', one_div, inv_div]
  unfold atom factor
  rw [Gamma_add_one h.ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem atom_one {u v : ℝ} (hu : 0 ≤ u) :
    atom u v 1 = if v = 0 then 1 else 0 := by
  by_cases h : v = 0
  · have hp := Gamma_pos_of_pos (show 0 < u+1 by linarith)
    simp [h, atom, factor, div_self hp.ne']
  simp [atom, h, zero_rpow h]

theorem atom_deriv {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (z : ℝ) : HasDerivAt (fun y => (y-z)*atom u v y)
      (betaPDFReal (u+1) (v+1) x - (1-z)*betaPDFReal (u+1) v x -
        z*betaPDFReal u (v+1) x) x := by
  have hx₀ := hx.1
  have hx₁ := sub_pos.mpr hx.2
  have d₁ := ((hasDerivAt_id' x).rpow_const (p := u) (.inl hx₀.ne')).const_mul (factor u v)
  have d₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := v) (.inl hx₁.ne')
  rw [pdf_parent hu hv hx, pdf_upper hv hx, pdf_lower hu hx]
  convert ((hasDerivAt_id' x).sub_const z).mul (d₁.mul d₂) using 1 <;> try rfl
  unfold atom
  simp only [Pi.mul_apply]
  rw [rpow_sub_one hx₀.ne', rpow_sub_one hx₁.ne']
  field_simp
  ring

/-- One integration by parts gives both adjacent beta differences (z = 0, 1)
and Pascal interpolation (z = q). Includes both endpoint ranks. -/
theorem beta_affine {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (z : ℝ) :
    betaTail (u+1) (v+1) q - (1-z)*betaTail (u+1) v q - z*betaTail u (v+1) q =
      (z-q)*atom u v q := by
  have a := show 0 < u+1 by linarith
  have b := show 0 < v+1 by linarith
  have c : Continuous (fun x : ℝ => (x-z)*atom u v x) :=
    (continuous_id'.sub continuous_const).mul
      ((continuous_const.mul (continuous_id'.rpow_const (fun _ => .inr hu))).mul
        ((continuous_const.sub continuous_id').rpow_const (fun _ => .inr hv)))
  have i₀ := (pdf_integrable a.le b.le).intervalIntegrable (a := q) (b := 1)
  have i₁ := ((pdf_integrable a.le hv).intervalIntegrable (a := q) (b := 1)).const_mul (1-z)
  have i₂ := ((pdf_integrable hu b.le).intervalIntegrable (a := q) (b := 1)).const_mul z
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le c.continuousOn
    (fun x hx => atom_deriv hu hv ⟨hq.1.trans hx.1,hx.2⟩ z) ((i₀.sub i₁).sub i₂)
  rw [intervalIntegral.integral_sub (i₀.sub i₁) i₂, intervalIntegral.integral_sub i₀ i₁,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, atom_one hu] at e
  simp only [betaTail, ite_eq_right b.ne', zero_add]
  linear_combination e

theorem pascal {n : ℕ} {q y : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) n) :
    F (n+1) q y = (1-q)*F n q y + q*F n q (y-1) := by
  have e := beta_affine hy.1 (sub_nonneg.mpr hy.2) hq q
  unfold F
  rw [Nat.cast_add, Nat.cast_one, show (n : ℝ)+1-y = n-y+1 by ring,
    show (n : ℝ)-(y-1) = n-y+1 by ring, sub_add_cancel]
  linear_combination e

theorem F_diff {n : ℕ} {q y : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) n) :
    F n q y - F n q (y-1) = atom y (n-y) q := by
  have e := beta_affine hy.1 (sub_nonneg.mpr hy.2) hq 0
  have f := beta_affine hy.1 (sub_nonneg.mpr hy.2) hq 1
  unfold F
  rw [show (n : ℝ)-(y-1) = n-y+1 by ring, sub_add_cancel]
  linear_combination f - e

theorem F_step {n : ℕ} {q y : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) n) : F n q (y-1) < F n q y := by
  rw [← sub_pos, F_diff hq hy]
  have a := Gamma_pos_of_pos (show 0 < y+1 by linarith [hy.1])
  have b := Gamma_pos_of_pos (show 0 < (n : ℝ)-y+1 by linarith [hy.2])
  have c := Gamma_pos_of_pos (show 0 < y+(n-y)+1 by linarith)
  have := hq.1
  have := sub_pos.mpr hq.2
  unfold atom factor
  positivity

end Critical

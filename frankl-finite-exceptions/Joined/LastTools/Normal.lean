module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic
public import Joined.LastTools.Defs

@[expose] public section

/-!
# The normal distribution function, Mills' bounds, and the solutions of Stein's equation

`phi`, `Phi` are the standard normal density and distribution function.
-/

open MeasureTheory Set Filter Topology

namespace LastTools

/-- The standard normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ := ∫ t in Iic x, phi t

lemma phi_eq : phi = ProbabilityTheory.gaussianPDFReal 0 1 := by
  ext x; simp [phi, ProbabilityTheory.gaussianPDFReal, div_eq_inv_mul]

lemma phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by simp [phi]

lemma integrable_phi : Integrable phi := by
  rw [phi_eq]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

lemma integral_phi : ∫ x, phi x = 1 := by
  rw [phi_eq]; exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-(x * phi x)) x := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_
    norm_num; ring
  refine ((h.exp).div_const (√(2 * Real.pi))).congr_deriv ?_
  unfold phi; ring

lemma continuous_phi : Continuous phi := by
  unfold phi; fun_prop

lemma Phi_eq_gaussian (x : ℝ) : Phi x = (ProbabilityTheory.gaussianReal 0 1).real (Iic x) := by
  rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    Phi, phi_eq]

lemma Phi_eq_cdf (x : ℝ) : Phi x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rw [Phi_eq_gaussian, ProbabilityTheory.cdf_eq_real]

lemma one_sub_Phi (x : ℝ) : 1 - Phi x = ∫ t in Ioi x, phi t := by
  have := integral_add_compl (measurableSet_Iic (a := x)) integrable_phi
  rw [compl_Iic, integral_phi] at this
  rw [Phi]; linarith

lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have h := integral_comp_neg_Iic (-x) phi
  rw [neg_neg] at h
  rw [one_sub_Phi, Phi, ← h]
  simp only [phi_neg]

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0; rw [neg_zero] at this; linarith

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h1 : Phi = fun y => Phi 0 + ∫ t in (0 : ℝ)..y, phi t := by
    ext y
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_phi.integrableOn
      integrable_phi.integrableOn]
    simp [Phi]
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_phi.intervalIntegrable _ _)
    (continuous_phi.stronglyMeasurableAtFilter _ _) continuous_phi.continuousAt).const_add _

lemma strictMono_Phi : StrictMono Phi := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hasDerivAt_Phi x).deriv]; exact phi_pos x

lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := integral_nonneg fun t => (phi_pos t).le

lemma Phi_pos (x : ℝ) : 0 < Phi x := (Phi_nonneg (x - 1)).trans_lt (strictMono_Phi (by linarith))

lemma Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have := Phi_pos (-x); rw [Phi_neg] at this; linarith

lemma phi_zero_sq : phi 0 ^ 2 * (2 * Real.pi) = 1 := by
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [phi]
  rw [div_pow, Real.sq_sqrt this.le]
  field_simp
  simp

/-- `1 / φ(0) = √(2π) < 2.52`. -/
lemma phi_zero_gt : 1 / 2.52 < phi 0 := by
  have h := phi_zero_sq
  have h1 := Real.pi_lt_d2
  have h2 := phi_pos 0
  by_contra hc
  push Not at hc
  have : phi 0 ^ 2 ≤ (1 / 2.52) ^ 2 := pow_le_pow_left₀ h2.le hc 2
  norm_num at this h1
  nlinarith [Real.pi_pos]

lemma phi_zero_lt : phi 0 < 0.4 := by
  have h := phi_zero_sq
  have h1 := Real.pi_gt_d2
  have h2 := phi_pos 0
  by_contra hc
  push Not at hc
  have : (0.4 : ℝ) ^ 2 ≤ phi 0 ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  norm_num at this h1
  nlinarith

lemma phi_le_zero (x : ℝ) : phi x ≤ phi 0 := by
  unfold phi
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg x]

lemma tendsto_phi : Tendsto phi atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    have h1 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
    have := tendsto_neg_atTop_atBot.comp h1
    refine this.congr fun x => ?_
    simp [neg_div]
  have := (Real.tendsto_exp_atBot.comp h).div_const (√(2 * Real.pi))
  rw [zero_div] at this
  exact this

/-- **Mills' upper bound.** -/
lemma mills (x : ℝ) : x * (1 - Phi x) ≤ phi x := by
  rcases le_total x 0 with hx | hx
  · have h1 := Phi_lt_one x
    have h2 := phi_pos x
    nlinarith
  have hd : ∀ t ∈ Ici x, HasDerivAt (fun t => -phi t) (t * phi t) t := fun t _ =>
    (hasDerivAt_phi t).neg.congr_deriv (neg_neg _)
  have hp : ∀ t ∈ Ioi x, 0 ≤ t * phi t := fun t ht =>
    mul_nonneg (hx.trans (le_of_lt ht)) (phi_pos t).le
  have hl : Tendsto (fun t => -phi t) atTop (𝓝 0) := by simpa using tendsto_phi.neg
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl
  have h2 := integrableOn_Ioi_deriv_of_nonneg' hd hp hl
  rw [one_sub_Phi, ← integral_const_mul]
  calc _ ≤ ∫ t in Ioi x, t * phi t :=
        setIntegral_mono_on (integrable_phi.integrableOn.const_mul x) h2 measurableSet_Ioi
          fun t ht => mul_le_mul_of_nonneg_right (le_of_lt ht) (phi_pos t).le
    _ = phi x := by rw [h1]; ring

lemma mills_neg (x : ℝ) : 0 ≤ phi x + x * Phi x := by
  have := mills (-x)
  rw [Phi_neg, phi_neg] at this
  linarith

lemma tendsto_Phi : Tendsto Phi atTop (𝓝 1) := by
  have h : Tendsto (fun x => 1 - phi x) atTop (𝓝 1) := by simpa using tendsto_phi.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun x => (Phi_lt_one x).le)
  filter_upwards [eventually_ge_atTop 1] with x hx
  have h1 := mills x
  have h2 := Phi_lt_one x
  nlinarith

/-- **Mills' lower bound.** -/
lemma mills_lower (x : ℝ) : x * phi x ≤ (1 + x ^ 2) * (1 - Phi x) := by
  have hp : ∀ y : ℝ, (0 : ℝ) < 1 + y ^ 2 := fun y => by positivity
  set k : ℝ → ℝ := fun y => (1 - Phi y) - y * phi y / (1 + y ^ 2) with hk
  have hd : ∀ y, HasDerivAt k (-(2 * phi y / (1 + y ^ 2) ^ 2)) y := by
    intro y
    have h1 := (hasDerivAt_Phi y).const_sub 1
    have h2 := (hasDerivAt_id y).mul (hasDerivAt_phi y)
    have h3 := ((hasDerivAt_pow 2 y).const_add 1)
    refine (h1.sub (h2.div h3 (hp y).ne')).congr_deriv ?_
    have := (hp y).ne'
    simp only [Pi.mul_apply, id]
    field_simp
    norm_num
    ring
  have hanti : Antitone k := antitone_of_deriv_nonpos (fun y => (hd y).differentiableAt) fun y => by
    rw [(hd y).deriv]
    have := phi_pos y
    have := hp y
    exact neg_nonpos.2 (by positivity)
  have hlim : Tendsto k atTop (𝓝 0) := by
    have h1 : Tendsto (fun y => 1 - Phi y) atTop (𝓝 0) := by simpa using tendsto_Phi.const_sub 1
    have h2 : Tendsto (fun y => y * phi y / (1 + y ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_phi
      · filter_upwards [eventually_ge_atTop 0] with y hy
        have := (phi_pos y).le
        have := hp y
        positivity
      · filter_upwards with y
        rw [div_le_iff₀ (hp y), mul_comm]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - 1)]) (phi_pos y).le
    simpa using h1.sub h2
  have h0 : 0 ≤ k x := hanti.le_of_tendsto hlim x
  simp only [hk] at h0
  rw [sub_nonneg, div_le_iff₀ (hp x)] at h0
  linarith

/-- `Φ/φ`. -/
noncomputable def ratio (x : ℝ) : ℝ := Phi x / phi x

lemma ratio_pos (x : ℝ) : 0 < ratio x := div_pos (Phi_pos x) (phi_pos x)

lemma hasDerivAt_ratio (x : ℝ) : HasDerivAt ratio (1 + x * ratio x) x := by
  refine ((hasDerivAt_Phi x).div (hasDerivAt_phi x) (phi_pos x).ne').congr_deriv ?_
  have := (phi_pos x).ne'
  unfold ratio; field_simp; ring

lemma ratio_deriv_nonneg (x : ℝ) : 0 ≤ 1 + x * ratio x := by
  have h1 := mills_neg x
  have h2 := phi_pos x
  have : 1 + x * ratio x = (phi x + x * Phi x) / phi x := by unfold ratio; field_simp
  rw [this]; positivity

lemma ratio_mono : Monotone ratio :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_ratio x).differentiableAt) fun x => by
    rw [(hasDerivAt_ratio x).deriv]; exact ratio_deriv_nonneg x

lemma ratio_zero_lt : ratio 0 < 1.26 := by
  rw [ratio, Phi_zero, div_lt_iff₀ (phi_pos 0)]
  have := phi_zero_gt
  norm_num at this ⊢
  linarith

lemma ratio_neg (x : ℝ) : ratio (-x) = (1 - Phi x) / phi x := by rw [ratio, Phi_neg, phi_neg]

/-- The bounded solution of `f' - x f = 1_{x ≤ z} - Φ(z)`. -/
noncomputable def stein (z x : ℝ) : ℝ := (Phi (min x z) - Phi x * Phi z) / phi x

lemma stein_of_le {z x : ℝ} (h : x ≤ z) : stein z x = ratio x * (1 - Phi z) := by
  rw [stein, min_eq_left h, ratio]; ring

lemma stein_of_ge {z x : ℝ} (h : z ≤ x) : stein z x = ratio (-x) * Phi z := by
  rw [stein, min_eq_right h, ratio_neg]; ring

lemma stein_nonneg (z x : ℝ) : 0 ≤ stein z x := by
  rcases le_total x z with h | h
  · rw [stein_of_le h]; exact mul_nonneg (ratio_pos x).le (by linarith [Phi_lt_one z])
  · rw [stein_of_ge h]; exact mul_nonneg (ratio_pos _).le (Phi_nonneg z)

lemma stein_le (z x : ℝ) : stein z x ≤ 1.26 := by
  -- both cases reduce to `Φ(1-Φ)/φ`
  have key : ratio x * (1 - Phi x) ≤ 1.26 := by
    have h1 := Phi_lt_one x
    have h2 := Phi_pos x
    have h0 := ratio_zero_lt
    rcases le_total x 0 with h | h
    · have h3 := ratio_mono h
      have h4 := ratio_pos x
      nlinarith
    · have e : ratio x * (1 - Phi x) = ratio (-x) * Phi x := by rw [ratio_neg, ratio]; ring
      have h3 := ratio_mono (neg_nonpos.2 h)
      have h4 := ratio_pos (-x)
      rw [e]; nlinarith
  refine le_trans ?_ key
  rcases le_total x z with h | h
  · rw [stein_of_le h]
    exact mul_le_mul_of_nonneg_left (by linarith [strictMono_Phi.monotone h]) (ratio_pos x).le
  · rw [stein_of_ge h, show ratio x * (1 - Phi x) = ratio (-x) * Phi x by rw [ratio_neg, ratio]; ring]
    exact mul_le_mul_of_nonneg_left (strictMono_Phi.monotone h) (ratio_pos _).le

/-- `|f'| ≤ 1`. -/
lemma stein_deriv_le (z x : ℝ) : |x * stein z x + (if x ≤ z then 1 else 0) - Phi z| ≤ 1 := by
  have hz0 := Phi_pos z
  have hz1 := Phi_lt_one z
  have hx0 := Phi_pos x
  have hx1 := Phi_lt_one x
  by_cases h : x ≤ z
  · rw [stein_of_le h, ite_eq_left h]
    have e : x * (ratio x * (1 - Phi z)) + 1 - Phi z = (1 - Phi z) * (1 + x * ratio x) := by ring
    have h1 := ratio_deriv_nonneg x
    rw [e, abs_of_nonneg (mul_nonneg (by linarith) h1)]
    rcases le_total x 0 with hx | hx
    · have := mul_nonneg (neg_nonneg.2 hx) (ratio_pos x).le
      nlinarith
    · have h2 : (1 - Phi x) * (1 + x * ratio x) ≤ 1 := by
        have : (1 - Phi x) * (1 + x * ratio x) =
            1 - Phi x + Phi x * (x * (1 - Phi x) / phi x) := by unfold ratio; ring
        rw [this]
        have h3 : x * (1 - Phi x) / phi x ≤ 1 := (div_le_one (phi_pos x)).2 (mills x)
        nlinarith
      have h3 := strictMono_Phi.monotone h
      nlinarith
  · push Not at h
    rw [stein_of_ge h.le, ite_eq_right (not_le.2 h)]
    have e : x * (ratio (-x) * Phi z) + 0 - Phi z = -(Phi z * (1 + -x * ratio (-x))) := by ring
    have h1 := ratio_deriv_nonneg (-x)
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg hz0.le h1)]
    rcases le_total 0 x with hx | hx
    · have := mul_nonneg hx (ratio_pos (-x)).le
      nlinarith
    · have h2 : Phi x * (1 + -x * ratio (-x)) ≤ 1 := by
        have : Phi x * (1 + -x * ratio (-x)) =
            Phi x + (1 - Phi x) * (-(x * Phi x) / phi x) := by rw [ratio_neg]; ring
        rw [this]
        have h3 : -(x * Phi x) / phi x ≤ 1 :=
          (div_le_one (phi_pos x)).2 (by linarith [mills_neg x])
        nlinarith
      have h3 := strictMono_Phi.monotone h.le
      nlinarith

/-- `f - min(·, z)` is differentiable everywhere. -/
lemma hasDerivAt_stein (z x : ℝ) :
    HasDerivAt (fun u => stein z u - min u z) (x * stein z x - Phi z) x := by
  have hL : ∀ u, HasDerivAt (fun u => ratio u * (1 - Phi z) - u)
      ((1 + u * ratio u) * (1 - Phi z) - 1) u := fun u =>
    ((hasDerivAt_ratio u).mul_const _).sub (hasDerivAt_id u)
  have hR : ∀ u, HasDerivAt (fun u => ratio (-u) * Phi z - z)
      (-(1 + -u * ratio (-u)) * Phi z) u := fun u => by
    have h1 := (hasDerivAt_ratio (-u)).comp u (hasDerivAt_neg u)
    refine ((h1.mul_const (Phi z)).sub_const z).congr_deriv ?_
    ring
  have eL : ∀ u ≤ z, stein z u - min u z = ratio u * (1 - Phi z) - u := fun u hu => by
    rw [stein_of_le hu, min_eq_left hu]
  have eR : ∀ u, z ≤ u → stein z u - min u z = ratio (-u) * Phi z - z := fun u hu => by
    rw [stein_of_ge hu, min_eq_right hu]
  rcases lt_trichotomy x z with h | h | h
  · have := (hL x).congr_of_eventuallyEq
      (f₁ := fun u => stein z u - min u z) (by
        filter_upwards [Iio_mem_nhds h] with u hu using eL u (le_of_lt hu))
    convert this using 1
    rw [stein_of_le h.le]; ring
  · subst h
    have h1 : HasDerivWithinAt (fun u => stein x u - min u x) (x * stein x x - Phi x) (Iic x) x := by
      have := ((hL x).hasDerivWithinAt (s := Iic x)).congr (fun u hu => eL u hu) (eL x le_rfl)
      convert this using 1
      rw [stein_of_le le_rfl]; ring
    have h2 : HasDerivWithinAt (fun u => stein x u - min u x) (x * stein x x - Phi x) (Ici x) x := by
      have := ((hR x).hasDerivWithinAt (s := Ici x)).congr (fun u hu => eR u hu) (eR x le_rfl)
      convert this using 1
      rw [stein_of_ge le_rfl]; ring
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have := (hR x).congr_of_eventuallyEq
      (f₁ := fun u => stein z u - min u z) (by
        filter_upwards [Ioi_mem_nhds h] with u hu using eR u (le_of_lt hu))
    convert this using 1
    rw [stein_of_ge h.le]; ring

end LastTools

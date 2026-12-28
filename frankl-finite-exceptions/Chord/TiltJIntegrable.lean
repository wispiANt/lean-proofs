module

public import Chord.AnalyticKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Set

namespace Chord

noncomputable def halfKernel (a s : ℝ) : ℝ :=
  ∫ r in 0..s, Real.exp (a*r)*(1-Real.exp (-r))

private theorem halfKernel_continuous (a : ℝ) : Continuous (halfKernel a) := by
  have hc : Continuous (fun r : ℝ => Real.exp (a*r)*(1-Real.exp (-r))) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

theorem halfKernel_eq_g_pos (m s : ℝ) : halfKernel (1-m) s = AnalyticKernel.g m s := by
  unfold halfKernel AnalyticKernel.g
  apply intervalIntegral.integral_congr
  intro r _
  change Real.exp ((1-m)*r)*(1-Real.exp (-r)) = AnalyticKernel.integrand m r
  rw [AnalyticKernel.integrand, mul_sub, mul_sub, mul_one, mul_one,
    ← Real.exp_add, ← Real.exp_add]
  rw [show -m*r+r = (1-m)*r by ring, show (1-m)*r+ -r = -m*r by ring]

theorem halfKernel_eq_g_neg (m s : ℝ) : halfKernel m s = AnalyticKernel.g m (-s) := by
  unfold halfKernel AnalyticKernel.g
  have he (r : ℝ) : Real.exp (m*r)*(1-Real.exp (-r)) = -AnalyticKernel.integrand m (-r) := by
    rw [AnalyticKernel.integrand, show -m * -r = m*r by ring]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero,
    intervalIntegral.integral_symm, neg_neg]

theorem halfKernel_nonneg (a : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ halfKernel a s := by
  apply intervalIntegral.integral_nonneg hs
  intro r hr
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr hr.1)))

theorem halfKernel_exp_lower {a s : ℝ} (ha : 0 ≤ a) (hs : 2 ≤ s) :
    (1-Real.exp (-1))*Real.exp (-a)*Real.exp (a*s) ≤ halfKernel a s := by
  let f (r : ℝ) := Real.exp (a*r)*(1-Real.exp (-r))
  let c := (1-Real.exp (-1))*Real.exp (a*(s-1))
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h₀ : 0 ≤ s-1 := by linarith
  have h₁ : s-1 ≤ s := by linarith
  have hp : 0 ≤ 1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hlow : ∀ r ∈ Icc (s-1) s, c ≤ f r := by
    intro r hr
    have hr₁ : 1 ≤ r := by linarith only [hs, hr.1]
    have he : f r = (1-Real.exp (-r))*Real.exp (a*r) := by dsimp [f]; ring
    rw [he]
    exact mul_le_mul (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hr₁)) 1)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.1 ha))
      (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hr₁])))
  have h := intervalIntegral.integral_mono_on (μ := volume) h₁ (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) hlow
  have hnon := halfKernel_nonneg a h₀
  change 0 ≤ ∫ r in 0..s-1, f r at hnon
  rw [intervalIntegral.integral_const, show s-(s-1)=1 by ring, one_smul] at h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (s-1)) (hc.intervalIntegrable (s-1) s)
  have hc' : c = (1-Real.exp (-1))*Real.exp (-a)*Real.exp (a*s) := by
    dsimp [c]
    rw [mul_assoc, ← Real.exp_add, show a*(s-1) = -a+a*s by ring]
  rw [← hc']
  change c ≤ ∫ r in 0..s, f r
  linarith only [h, hnon, hsplit]

theorem integrableOn_halfKernel_power {a γ v : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hv : 0 < v) (hγ : γ < (d : ℝ)*a) :
    IntegrableOn (fun t => v*Real.exp (γ*t)/(1+v*halfKernel a t)^d) (Ioi 0) := by
  let F (t : ℝ) := v*Real.exp (γ*t)/(1+v*halfKernel a t)^d
  let c := v*((1-Real.exp (-1))*Real.exp (-a))
  have hc : 0 < c :=
    mul_pos hv (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (Real.exp_pos _))
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < 1+v*halfKernel a t :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv.le (halfKernel_nonneg a ht))
  have hmeas : ContinuousOn F (Ici 0) := by
    have hnum : Continuous (fun t : ℝ => v*Real.exp (γ*t)) := by fun_prop
    apply ContinuousOn.div
    · exact hnum.continuousOn
    · exact ((continuous_const.add (continuous_const.mul (halfKernel_continuous a))).pow d).continuousOn
    · exact fun t ht => pow_ne_zero _ (hpos t ht).ne'
  have hi₁ : IntegrableOn F (Ioc 0 2) := by
    apply (ContinuousOn.integrableOn_Icc (hmeas.mono (fun _ ht => ht.1))).mono_set
      Ioc_subset_Icc_self
  have hi₂ : IntegrableOn F (Ioi 2) := by
    have hi := (integrableOn_exp_mul_Ioi (sub_neg.mpr hγ) 2).const_mul (v/c^d)
    have hsub : Ioi (2 : ℝ) ⊆ Ici 0 := fun _ ht => (show (0 : ℝ) < 2 by norm_num).le.trans ht.le
    have hm := (hmeas.aestronglyMeasurable (μ := volume) measurableSet_Ici).mono_measure
      (Measure.restrict_mono hsub le_rfl)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (2 : ℝ))] F := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (2 : ℝ)) measurableSet_Ioi] with t ht
      exact div_nonneg (mul_nonneg hv.le (Real.exp_pos _).le) (pow_nonneg (hpos t (hsub ht)).le _)
    apply hi.mono_nonneg hm hnn
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (2 : ℝ)) measurableSet_Ioi] with t ht
    have ht' : 2 ≤ t := (show 2 < t from ht).le
    have hmid : c*Real.exp (a*t) ≤ v*halfKernel a t := by
      simpa only [c, mul_assoc] using mul_le_mul_of_nonneg_left (halfKernel_exp_lower ha ht') hv.le
    have h₁ : c*Real.exp (a*t) ≤ 1+v*halfKernel a t :=
      hmid.trans (le_add_of_nonneg_left zero_le_one)
    have h₂ : (c*Real.exp (a*t))^d ≤ (1+v*halfKernel a t)^d :=
      pow_le_pow_left₀ (mul_nonneg hc.le (Real.exp_pos _).le) h₁ _
    calc
      F t ≤ v*Real.exp (γ*t)/(c*Real.exp (a*t))^d :=
        div_le_div_of_nonneg_left (mul_nonneg hv.le (Real.exp_pos _).le)
          (pow_pos (mul_pos hc (Real.exp_pos _)) _) h₂
      _ = (v/c^d)*Real.exp ((γ-(d : ℝ)*a)*t) := by
        rw [mul_pow, ← Real.exp_nat_mul, sub_mul, Real.exp_sub]
        field_simp
  rw [show Ioi (0 : ℝ) = Ioc 0 2 ∪ Ioi 2 by ext t; simp only [mem_Ioi, mem_Ioc, mem_union]; grind]
  exact hi₁.union hi₂

end Chord

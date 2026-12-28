module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge
open Filter Topology in
theorem score_cap_gaussian_tail_budget (U : ℕ → ℝ) (e : ℕ → ℝ → ℝ) (b p : ℝ)
    (hb : 0 < b) (hp : 1 ≤ p) (hu : Tendsto U atTop atTop)
    (he : ∀ n, Measurable (e n)) (he₀ : ∀ n z, 0 ≤ e n z)
    (hi : ∀ n, Integrable (fun z => (1+|z|^p)*e n z))
    (hl : Tendsto (fun n => ∫ z, (1+|z|^p)*e n z) atTop (𝓝 0)) :
    let err (n : ℕ) (t : ℝ) := 8*Real.exp (-b*t^2)+e n (-t)
    (∀ n, Integrable (e n)) ∧ Tendsto (fun n => ∫ z, e n z) atTop (𝓝 0) ∧
    ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      IntervalIntegrable (fun z => p*z^(p-1)*err n z) volume (R/2) (U n) ∧
      (∫ z in R/2..U n, p*z^(p-1)*err n z) ≤ ε := by
  intro err
  let H (n) (z : ℝ) := (1+|z|^p)*e n z
  have hle (n z) : e n z ≤ H n z := le_mul_of_one_le_left (he₀ n z)
    (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  have hie (n) : Integrable (e n) := (hi n).mono' (he n).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (he₀ n z)]; exact hle n z)
  refine ⟨hie,squeeze_zero (fun n => integral_nonneg (he₀ n))
    (fun n => integral_mono (hie n) (hi n) (hle n)) hl,?_⟩
  let F (z : ℝ) := p*z^(p-1)*(8*Real.exp (-b*z^2))
  have hF : Integrable F := by
    have hi' := (integrable_rpow_mul_exp_neg_mul_sq hb (show -1 < p-1 by linarith)).const_mul (8*p)
    exact hi'.congr (ae_of_all _ fun z => by unfold F; ring)
  have ht : Tendsto (fun R : ℝ => ∫ z in Ioi (R/2), F z) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have ht' : Tendsto (fun n => p*∫ z, H n z) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul p
  intro ε hε
  filter_upwards [ht.eventually_lt_const (half_pos hε),eventually_ge_atTop (2:ℝ)] with R hR hR₂
  filter_upwards [ht'.eventually_lt_const (half_pos hε),hu.eventually (eventually_ge_atTop (R/2))]
    with n hn hU
  have hp₀ : 0 < p := by linarith
  have hR' : 1 ≤ R/2 := by linarith
  let G (z : ℝ) := p*z^(p-1)*e n (-z)
  let Q (z : ℝ) := p*H n (-z)
  have hQ₀ (z) : 0 ≤ Q z := mul_nonneg hp₀.le ((he₀ _ _).trans (hle _ _))
  have hQ : Integrable Q :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable (hi n)).const_mul _
  have hq : (∫ z, Q z) ≤ ε/2 := by
    unfold Q
    rw [integral_const_mul,integral_neg_eq_self]
    exact hn.le
  have hG (z) (hz : z ∈ Ioi (R/2)) : 0 ≤ G z ∧ G z ≤ Q z := by
    have hz' := hR'.trans (le_of_lt hz)
    have ha := Real.rpow_le_rpow_of_exponent_le hz' (by linarith : p-1 ≤ p)
    unfold G Q H
    rw [abs_neg,abs_of_pos (show 0 < z by linarith),mul_assoc]
    exact ⟨mul_nonneg hp₀.le (mul_nonneg (Real.rpow_nonneg (by linarith) _) (he₀ _ _)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (ha.trans (le_add_of_nonneg_left zero_le_one)) (he₀ _ _)) hp₀.le⟩
  have hsub : Ioc (R/2) (U n) ⊆ Ioi (R/2) := fun _ hz => hz.1
  have hGm : Measurable G :=
    (measurable_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp)).measurable).mul
      ((he n).comp measurable_neg)
  have hGi : IntegrableOn G (Ioc (R/2) (U n)) :=
    hQ.integrableOn.mono' hGm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (hG z (hsub hz)).1]
      exact (hG z (hsub hz)).2)
  have hFi : IntegrableOn F (Ioc (R/2) (U n)) := hF.integrableOn
  have hF' : (∫ z in Ioc (R/2) (U n), F z) ≤ ε/2 := by
    refine le_trans (setIntegral_mono_set hF.integrableOn ?_ (ae_of_all _ fun z hz => hsub hz)) hR.le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    change 0 ≤ F z
    have hz' : 0 < z := lt_of_le_of_lt (by linarith : 0 ≤ R/2) hz
    unfold F; positivity
  have hG' : (∫ z in Ioc (R/2) (U n), G z) ≤ ε/2 := by
    refine (integral_mono_ae hGi hQ.integrableOn ?_).trans
      ((setIntegral_le_integral hQ (ae_of_all _ hQ₀)).trans hq)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact (hG z (hsub hz)).2
  have hfg : (fun z => p*z^(p-1)*err n z) = fun z => F z+G z := by
    funext z; unfold F G err; ring
  rw [hfg,intervalIntegrable_iff_integrableOn_Ioc_of_le hU,
    intervalIntegral.integral_of_le hU,integral_add hFi hGi]
  exact ⟨hFi.add hGi,by linarith only [hF',hG']⟩
end WindowMerge

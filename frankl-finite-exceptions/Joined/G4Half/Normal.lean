module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The normal integral `Phi`, its density `phi` and its inverse `probit`. -/

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open Diffuse.PriceNoise

namespace HalfBound

/-- Standard normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

/-- Inverse of `Phi` on `(0,1)`. -/
noncomputable def probit (p : ℝ) : ℝ := sInf {x | p ≤ Phi x}

/-- Standard normal density. -/
noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma phi_eq (x : ℝ) : phi x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

lemma phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero

lemma continuous_phi : Continuous phi := by
  have : phi = fun x ↦ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := funext phi_eq
  rw [this]; fun_prop

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have : phi = fun x ↦ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := funext phi_eq
  rw [this]
  have h := ((((hasDerivAt_pow 2 x).neg).div_const 2).exp).const_mul (√(2 * π))⁻¹
  refine h.congr_deriv ?_
  simp; ring

lemma integrable_phi : Integrable phi := integrable_gaussianPDFReal 0 1

lemma Phi_sub {a b : ℝ} : Phi b - Phi a = ∫ x in a..b, phi x := by
  have e : ∀ x, Phi x = ∫ t in Iic x, phi t := by
    intro x
    rw [Phi, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun t ↦ gaussianPDFReal_nonneg 0 1 t)]
    rfl
  rw [e, e, intervalIntegral.integral_Iic_sub_Iic integrable_phi.integrableOn
    integrable_phi.integrableOn]

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := x - 1) (b := x)
    (continuous_phi.intervalIntegrable _ _) (continuous_phi.stronglyMeasurableAtFilter _ _)
    continuous_phi.continuousAt
  have h2 := h.const_add (Phi (x - 1))
  refine h2.congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun y ↦ ?_
  change Phi y = Phi (x - 1) + ∫ t in (x - 1)..y, phi t
  rw [← Phi_sub]; ring

lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_Phi x).continuousAt

lemma strictMono_Phi : StrictMono Phi :=
  strictMono_of_hasDerivAt_pos hasDerivAt_Phi phi_pos

lemma Phi_eq_cdf (x : ℝ) : Phi x = cdf (gaussianReal 0 1) x := (cdf_eq_real _ x).symm

lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  simpa only [← Phi_eq_cdf] using (tendsto_cdf_atTop (gaussianReal 0 1)).congr
    (fun x ↦ (Phi_eq_cdf x).symm)

lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) :=
  (tendsto_cdf_atBot (gaussianReal 0 1)).congr (fun x ↦ (Phi_eq_cdf x).symm)

lemma Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt measureReal_nonneg (strictMono_Phi (show x - 1 < x by linarith))

lemma Phi_lt_one (x : ℝ) : Phi x < 1 :=
  lt_of_lt_of_le (strictMono_Phi (show x < x + 1 by linarith)) measureReal_le_one

lemma exists_Phi_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∃ x, Phi x = p := by
  obtain ⟨a, ha⟩ := (tendsto_Phi_atBot.eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := (tendsto_Phi_atTop.eventually (lt_mem_nhds h1)).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_Phi ⟨a, ha.le⟩ ⟨b, hb.le⟩

@[simp] lemma probit_Phi (x : ℝ) : probit (Phi x) = x := by
  have : {y | Phi x ≤ Phi y} = Ici x := by ext y; simp [strictMono_Phi.le_iff_le]
  rw [probit, this, csInf_Ici]

lemma Phi_probit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : Phi (probit p) = p := by
  obtain ⟨x, rfl⟩ := exists_Phi_eq h0 h1
  rw [probit_Phi]

lemma probit_le_iff {p x : ℝ} (h0 : 0 < p) (h1 : p < 1) : probit p ≤ x ↔ p ≤ Phi x := by
  rw [← strictMono_Phi.le_iff_le, Phi_probit h0 h1]

lemma le_probit_iff {p x : ℝ} (h0 : 0 < p) (h1 : p < 1) : x ≤ probit p ↔ Phi x ≤ p := by
  rw [← strictMono_Phi.le_iff_le, Phi_probit h0 h1]

lemma lt_probit_iff {p x : ℝ} (h0 : 0 < p) (h1 : p < 1) : x < probit p ↔ Phi x < p := by
  rw [← strictMono_Phi.lt_iff_lt, Phi_probit h0 h1]

lemma probit_lt_iff {p x : ℝ} (h0 : 0 < p) (h1 : p < 1) : probit p < x ↔ p < Phi x := by
  rw [← strictMono_Phi.lt_iff_lt, Phi_probit h0 h1]

lemma continuousAt_probit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ContinuousAt probit p := by
  have hI : ∀ᶠ q in 𝓝 p, 0 < q ∧ q < 1 := (lt_mem_nhds h0).and (gt_mem_nhds h1)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [hI, lt_mem_nhds ((lt_probit_iff h0 h1).1 ha)] with q hq h
    exact (lt_probit_iff hq.1 hq.2).2 h
  · filter_upwards [hI, gt_mem_nhds ((probit_lt_iff h0 h1).1 ha)] with q hq h
    exact (probit_lt_iff hq.1 hq.2).2 h

lemma hasDerivAt_probit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt probit (phi (probit p))⁻¹ p := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_probit h0 h1) (hasDerivAt_Phi _)
    (phi_pos _).ne' ?_
  filter_upwards [lt_mem_nhds h0, gt_mem_nhds h1] with q hq hq'
  exact Phi_probit hq hq'

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by simp [phi_eq]

lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have h : ∀ y, HasDerivAt (fun y ↦ Phi (-y) + Phi y) 0 y := by
    intro y
    have := ((hasDerivAt_Phi (-y)).scomp y (hasDerivAt_neg y)).add (hasDerivAt_Phi y)
    refine this.congr_deriv ?_
    simp [phi_neg]
  have hc : ∀ y, Phi (-y) + Phi y = Phi (-x) + Phi x := fun y ↦
    is_const_of_deriv_eq_zero (fun y ↦ (h y).differentiableAt) (fun y ↦ (h y).deriv) y x
  have hl : Tendsto (fun y ↦ Phi (-y) + Phi y) atTop (𝓝 (0 + 1)) :=
    (tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot).add tendsto_Phi_atTop
  have := tendsto_nhds_unique hl ((tendsto_const_nhds (x := Phi (-x) + Phi x)).congr
    fun y ↦ (hc y).symm)
  linarith

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  rw [neg_zero] at this; linarith

lemma probit_neg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : probit (1 - p) = -probit p := by
  obtain ⟨x, rfl⟩ := exists_Phi_eq h0 h1
  rw [← Phi_neg, probit_Phi, probit_Phi]

/-- First derivative of `probit ∘ F`. -/
lemma hasDerivAt_probit_comp {F : ℝ → ℝ} {F' t : ℝ} (hF : HasDerivAt F F' t)
    (h0 : 0 < F t) (h1 : F t < 1) :
    HasDerivAt (fun t ↦ probit (F t)) (F' / phi (probit (F t))) t := by
  refine ((hasDerivAt_probit h0 h1).comp t hF).congr_deriv ?_
  rw [div_eq_inv_mul]

/-- Second derivative of `V = probit ∘ F`: `V'' = F''/φ(V) + V V'^2`. -/
lemma hasDerivAt_probit_comp2 {F F1 : ℝ → ℝ} {F2 t : ℝ} (hF : HasDerivAt F (F1 t) t)
    (hF1 : HasDerivAt F1 F2 t) (h0 : 0 < F t) (h1 : F t < 1) :
    HasDerivAt (fun t ↦ F1 t / phi (probit (F t)))
      (F2 / phi (probit (F t)) + probit (F t) * (F1 t / phi (probit (F t))) ^ 2) t := by
  have h := (hasDerivAt_phi (probit (F t))).comp t (hasDerivAt_probit_comp hF h0 h1)
  have hp := phi_pos (probit (F t))
  refine (hF1.div h hp.ne').congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

end HalfBound

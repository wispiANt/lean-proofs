module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import FixedProof.Close.NormalTail
public import Joined.G4Half.Normal
public import Joined.PriceNoiseDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Auxiliary Gaussian estimates and orthogonal splitting

Reuses `HalfBound.Phi`, `HalfBound.phi`, `Diffuse.PriceNoise.dens`, `Diffuse.PriceNoise.stdGaussian_eq_withDensity`,
and `Diffuse.PriceNoise.integrable_exp_quad`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace LastClose

open HalfBound (Phi phi phi_eq phi_pos continuous_phi hasDerivAt_phi integrable_phi Phi_sub hasDerivAt_Phi continuous_Phi strictMono_Phi tendsto_Phi_atTop tendsto_Phi_atBot Phi_pos Phi_lt_one Phi_neg Phi_zero)
open Diffuse.PriceNoise (dens dens_pos continuous_dens stdGaussian_eq_withDensity integral_stdGaussian)

/-! ## Gaussian translation bounds (Cauchy–Schwarz) -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma integral_exp_linear_stdGaussian (w : E) :
    ∫ x, rexp ⟪w, x⟫ ∂(stdGaussian E) = rexp (‖w‖ ^ 2 / 2) := by
  rw [integral_stdGaussian]
  have hfun : (fun x : E => rexp ⟪w, x⟫ * dens x) =
      fun x : E => rexp (‖w‖ ^ 2 / 2) * dens (x - w) := by
    ext x; unfold dens
    have hn : ‖x - w‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪w, x⟫ + ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hn]
    have he : rexp ⟪w, x⟫ * rexp (-(1 / 2) * ‖x‖ ^ 2) =
        rexp (‖w‖ ^ 2 / 2) * rexp (-(1 / 2) * (‖x‖ ^ 2 - 2 * ⟪w, x⟫ + ‖w‖ ^ 2)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have hmul : rexp ⟪w, x⟫ * ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * rexp (-(1 / 2) * ‖x‖ ^ 2)) =
        (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (rexp ⟪w, x⟫ * rexp (-(1 / 2) * ‖x‖ ^ 2)) := by ring
    rw [hmul, he]; ring
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (dens : E → ℝ) w,
    Diffuse.PriceNoise.integral_dens, mul_one]

lemma integrable_exp_linear_stdGaussian (w : E) :
    Integrable (fun x : E => rexp ⟪w, x⟫) (stdGaussian E) := by
  by_contra h
  have := integral_undef h
  rw [integral_exp_linear_stdGaussian] at this
  exact (exp_pos _).ne' this

/-- Translation Radon–Nikodym identity for `stdGaussian E`. -/
lemma stdGaussian_real_add_eq (A : Set E) (hA : MeasurableSet A) (v : E) :
    (stdGaussian E).real ((fun x => x + v) '' A) =
      ∫ x, A.indicator (fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)) x ∂(stdGaussian E) := by
  have heq : (fun x => x + v) '' A = (fun x => x - v) ⁻¹' A := by
    ext y; simp [sub_eq_add_neg]
  rw [heq, Measure.real, stdGaussian_eq_withDensity,
    withDensity_apply _ (hA.preimage (measurable_sub_const v))]
  have h1 : ∫⁻ y in (fun x => x - v) ⁻¹' A, ENNReal.ofReal (dens y) =
      ∫⁻ x in A, ENNReal.ofReal (dens (x + v)) := by
    rw [← lintegral_indicator (hA.preimage (measurable_sub_const v)),
        ← lintegral_indicator hA]
    have hcomp := MeasureTheory.lintegral_sub_right_eq_self
      (μ := (volume : Measure E))
      (fun x => A.indicator (fun x => ENNReal.ofReal (dens (x + v))) x) v
    rw [← hcomp]
    congr 1; funext y
    by_cases hy : y - v ∈ A
    · rw [Set.indicator_of_mem (show y ∈ (fun x => x - v) ⁻¹' A from hy), Set.indicator_of_mem hy,
        sub_add_cancel]
    · rw [Set.indicator_of_notMem (show y ∉ (fun x => x - v) ⁻¹' A from hy),
        Set.indicator_of_notMem hy]
  rw [h1]
  have hdens : ∀ x : E, dens (x + v) = rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2) * dens x := by
    intro x; unfold dens
    have hn : ‖x + v‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪v, x⟫ + ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm]
    rw [hn]
    have : rexp (-(1 / 2) * (‖x‖ ^ 2 + 2 * ⟪v, x⟫ + ‖v‖ ^ 2)) =
        rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2) * rexp (-(1 / 2) * ‖x‖ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [this]; ring
  simp_rw [hdens]
  have hint : Integrable (A.indicator fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)) (stdGaussian E) := by
    refine Integrable.indicator ?_ hA
    have h := (integrable_exp_linear_stdGaussian (-v)).mul_const (rexp (-‖v‖ ^ 2 / 2))
    refine h.congr (Eventually.of_forall fun x => ?_)
    change rexp ⟪-v, x⟫ * rexp (-‖v‖ ^ 2 / 2) = rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)
    rw [← exp_add, inner_neg_left]; ring_nf
  rw [← stdGaussian_eq_withDensity, integral_stdGaussian]
  have hnonneg : ∀ x, 0 ≤ A.indicator (fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)) x * dens x :=
    fun x => mul_nonneg (indicator_nonneg (fun _ _ => (exp_pos _).le) x) (dens_pos x).le
  have hint_vol : Integrable (fun x => A.indicator (fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)) x * dens x) volume := by
    have := hint
    rw [stdGaussian_eq_withDensity] at this
    have hi := (integrable_withDensity_iff
      (by have := (continuous_dens (E := E)).measurable; fun_prop)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp this
    refine hi.congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (dens_pos x).le]
  have hlint_eq : ∫⁻ x in A, ENNReal.ofReal (rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2) * dens x) =
      ∫⁻ x, ENNReal.ofReal (A.indicator (fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)) x * dens x) := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_vol (Eventually.of_forall hnonneg),
      ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

private lemma dens_weight_moments (v : E) :
    let w : E → ℝ := fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)
    Integrable w (stdGaussian E) ∧ ∫ x, w x ∂(stdGaussian E) = 1 ∧
    Integrable (fun x => w x ^ 2) (stdGaussian E) ∧
    ∫ x, w x ^ 2 ∂(stdGaussian E) = rexp (‖v‖ ^ 2) := by
  intro w
  have hw_eq : w = fun x => rexp ⟪-v, x⟫ * rexp (-‖v‖ ^ 2 / 2) := by
    ext x; dsimp only [w]; rw [← exp_add, inner_neg_left]; ring_nf
  have hw_sq : ∀ x, w x ^ 2 = rexp (-‖v‖ ^ 2) * rexp ⟪-(2 : ℝ) • v, x⟫ := by
    intro x; dsimp only [w]; rw [sq, ← exp_add, ← exp_add, inner_smul_left]
    simp only [conj_trivial]; congr 1; ring
  have hw_int1 : Integrable w (stdGaussian E) := by
    rw [hw_eq]; exact (integrable_exp_linear_stdGaussian (-v)).mul_const _
  have hw_val1 : ∫ x, w x ∂(stdGaussian E) = 1 := by
    rw [hw_eq, integral_mul_const, integral_exp_linear_stdGaussian, norm_neg, ← exp_add]
    have : ‖v‖ ^ 2 / 2 + -‖v‖ ^ 2 / 2 = 0 := by ring
    rw [this, exp_zero]
  have hw_int2 : Integrable (fun x => w x ^ 2) (stdGaussian E) :=
    ((integrable_exp_linear_stdGaussian (-(2 : ℝ) • v)).const_mul _).congr
      (Eventually.of_forall fun x => (hw_sq x).symm)
  have hw_val2 : ∫ x, w x ^ 2 ∂(stdGaussian E) = rexp (‖v‖ ^ 2) := by
    simp_rw [hw_sq, integral_const_mul, integral_exp_linear_stdGaussian]
    rw [← exp_add, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  exact ⟨hw_int1, hw_val1, hw_int2, hw_val2⟩

/-- Cauchy–Schwarz translation bound: `γ(A + v) ≤ √(γ(A)) * exp(‖v‖² / 2)`. -/
lemma stdGaussian_real_add_le {A : Set E} (hA : MeasurableSet A) (v : E) :
    (stdGaussian E).real ((fun x => x + v) '' A) ≤
      √((stdGaussian E).real A) * rexp (‖v‖ ^ 2 / 2) := by
  rw [stdGaussian_real_add_eq A hA v]
  set w : E → ℝ := fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)
  obtain ⟨_, _, hw_int, hw_val⟩ := dens_weight_moments v
  have hmem : MemLp (A.indicator fun _ : E => (1 : ℝ)) 2 (stdGaussian E) :=
    (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hwm : MemLp w 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq (by unfold w; fun_prop)).mpr hw_int
  have heq_f : (fun x => A.indicator w x) = fun x => A.indicator (fun _ => (1 : ℝ)) x * w x := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [heq_f]
  rw [← show ENNReal.ofReal 2 = 2 by norm_num] at hmem hwm
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hmem hwm
  simp only [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _),
    Real.rpow_two] at hcs
  have hcs' : ∫ x, A.indicator (fun _ => (1 : ℝ)) x * w x ∂(stdGaussian E) ≤
      (∫ x, (A.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(stdGaussian E)) ^ (1 / 2 : ℝ) *
      (∫ x, w x ^ 2 ∂(stdGaussian E)) ^ (1 / 2 : ℝ) := by
    simpa only [show ∀ x, |w x| = w x from fun x => abs_of_pos (exp_pos _)] using hcs
  refine hcs'.trans_eq ?_
  have h1 : ∫ x, (A.indicator (fun _ : E => (1 : ℝ)) x) ^ 2 ∂(stdGaussian E) =
      (stdGaussian E).real A := by
    have : (fun x : E => (A.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
        A.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [this, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  rw [h1, hw_val, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  congr 1
  rw [sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le, ← Real.exp_nat_mul]; congr 1; ring

/-- Translation TV bound: `|γ(A + v) - γ(A)| ≤ √2 * ‖v‖` for `‖v‖ ≤ 1`. -/
lemma stdGaussian_real_add_sub_le {A : Set E} (hA : MeasurableSet A) {v : E} (hv : ‖v‖ ≤ 1) :
    |(stdGaussian E).real ((fun x => x + v) '' A) - (stdGaussian E).real A| ≤ √2 * ‖v‖ := by
  rw [stdGaussian_real_add_eq A hA v]
  set w : E → ℝ := fun x => rexp (-⟪v, x⟫ - ‖v‖ ^ 2 / 2)
  obtain ⟨hw_int1, hw_val1, hw_int2, hw_val2⟩ := dens_weight_moments v
  have hd_val : ∫ x, (w x - 1) ^ 2 ∂(stdGaussian E) = rexp (‖v‖ ^ 2) - 1 := by
    have h1 : ∫ x, (w x - 1) ^ 2 ∂(stdGaussian E) =
        ∫ x, ((w x ^ 2 - 2 * w x) + 1) ∂(stdGaussian E) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h2 : Integrable (fun x => w x ^ 2 - 2 * w x) (stdGaussian E) :=
      hw_int2.sub (hw_int1.const_mul 2)
    rw [h1, integral_add h2 (integrable_const 1),
      integral_sub hw_int2 (hw_int1.const_mul 2), integral_const_mul, hw_val2, hw_val1]
    simp; ring
  have hint_ind : Integrable (A.indicator w) (stdGaussian E) := hw_int1.indicator hA
  have hsub : ∫ x, A.indicator w x ∂(stdGaussian E) - (stdGaussian E).real A =
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x * (w x - 1) ∂(stdGaussian E) := by
    have hA_eq : (stdGaussian E).real A = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂(stdGaussian E) := by
      rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
    rw [hA_eq, ← integral_sub hint_ind ((integrable_const (1 : ℝ)).indicator hA)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hsub]
  have hcs : |∫ x, A.indicator (fun _ => (1 : ℝ)) x * (w x - 1) ∂(stdGaussian E)| ≤
      √(∫ x, (A.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(stdGaussian E)) *
      √(∫ x, (w x - 1) ^ 2 ∂(stdGaussian E)) := by
    have h1 := abs_integral_le_integral_abs
      (f := fun x => A.indicator (fun _ => (1 : ℝ)) x * (w x - 1)) (μ := stdGaussian E)
    have hmem1 : MemLp (fun x => A.indicator (fun _ => (1 : ℝ)) x) 2 (stdGaussian E) :=
      (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
    have hmem2 : MemLp (fun x => w x - 1) 2 (stdGaussian E) :=
      (memLp_two_iff_integrable_sq (by unfold w; fun_prop)).mpr
        (by
          have e : (fun x => (w x - 1) ^ 2) = fun x => (w x ^ 2 - 2 * w x) + 1 := funext fun _ => by ring
          rw [e]; exact (hw_int2.sub (hw_int1.const_mul 2)).add (integrable_const 1))
    rw [← show ENNReal.ofReal 2 = 2 by norm_num] at hmem1 hmem2
    have h2 := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hmem1 hmem2
    refine h1.trans ?_
    calc ∫ x, |A.indicator (fun _ => (1 : ℝ)) x * (w x - 1)| ∂(stdGaussian E)
        = ∫ x, ‖A.indicator (fun _ => (1 : ℝ)) x‖ * ‖w x - 1‖ ∂(stdGaussian E) := by
          simp [abs_mul]
      _ ≤ _ := h2
      _ = _ := by
          simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two, ← sqrt_eq_rpow]
  refine hcs.trans ?_
  have hA1 : ∫ x, (A.indicator (fun _ : E => (1 : ℝ)) x) ^ 2 ∂(stdGaussian E) ≤ 1 := by
    have : (fun x : E => (A.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
        A.indicator (fun _ => (1 : ℝ)) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [this, integral_indicator_const _ hA, smul_eq_mul, mul_one]
    exact measureReal_le_one
  have hexp : rexp (‖v‖ ^ 2) - 1 ≤ 2 * ‖v‖ ^ 2 := by
    set u : ℝ := ‖v‖ ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : u ≤ 1 := by nlinarith [norm_nonneg v]
    have hbound := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
      (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hbound
    have hup : rexp u - (1 + u) ≤ u ^ 2 * (3 / 4) := by linarith [(abs_le.mp hbound).2]
    nlinarith
  calc √(∫ x, (A.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂(stdGaussian E)) *
        √(∫ x, (w x - 1) ^ 2 ∂(stdGaussian E))
      ≤ √1 * √(2 * ‖v‖ ^ 2) := by rw [hd_val]; gcongr
    _ = √2 * ‖v‖ := by simp [sqrt_mul, sqrt_sq (norm_nonneg v)]

/-! ## Orthogonal splitting along a unit vector -/

lemma stdGaussian_map_split {u : E} (hu : ‖u‖ = 1) :
    let K : Submodule ℝ E := (ℝ ∙ u)ᗮ
    ((gaussianReal 0 1).prod (stdGaussian K)).map (fun p => p.1 • u + p.2.1) = stdGaussian E := by
  intro K
  let φ : ℝ × K → E := fun p => p.1 • u + p.2.1
  have hφ : Continuous φ := by fun_prop
  have : IsProbabilityMeasure (((gaussianReal 0 1).prod (stdGaussian K)).map φ) :=
    ⟨by rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFun
  ext w
  rw [charFun_stdGaussian, charFun_apply, integral_map hφ.aemeasurable (by fun_prop)]
  set w1 : ℝ := ⟪u, w⟫
  set w2 : K := K.orthogonalProjectionOnto w
  have hw_orth : ∀ y : K, ⟪y.1, w⟫ = ⟪y, w2⟫ := by
    intro y
    rw [Submodule.coe_inner]
    have hmem : w - w2.1 ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have h0 : ⟪y.1, w - w2.1⟫ = 0 := hmem y.1 y.2
    rw [inner_sub_right] at h0; linarith
  have hw_split : w1 ^ 2 + ‖w2‖ ^ 2 = ‖w‖ ^ 2 := by
    have hmem : w = w1 • u + w2.1 := by
      have h1 : w - w2.1 ∈ (ℝ ∙ u)ᗮᗮ := Submodule.sub_starProjection_mem_orthogonal w
      rw [Submodule.orthogonal_orthogonal] at h1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
      have hc' : c = w1 := by
        have := congrArg (fun v => ⟪u, v⟫) hc
        simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
          inner_sub_right] at this
        have h0 : ⟪u, w2.1⟫ = 0 := w2.2 u (Submodule.mem_span_singleton_self u)
        linarith
      rw [← hc', hc]; abel
    have h0 : ⟪w1 • u, w2.1⟫ = 0 := by
      rw [real_inner_smul_left, w2.2 u (Submodule.mem_span_singleton_self u), mul_zero]
    rw [hmem, norm_add_sq_real, h0, mul_zero, add_zero, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs]
    rfl
  have hfun : ∀ p : ℝ × K, Complex.exp ((⟪φ p, w⟫ : ℝ) * Complex.I) =
      Complex.exp ((p.1 * w1 : ℝ) * Complex.I) * Complex.exp ((⟪p.2, w2⟫ : ℝ) * Complex.I) := by
    intro p; rw [← Complex.exp_add]; congr 1
    simp only [φ, inner_add_left, real_inner_smul_left, hw_orth]; push_cast; ring
  simp_rw [hfun]
  rw [integral_prod_mul (f := fun t : ℝ => Complex.exp ((t * w1 : ℝ) * Complex.I))
      (g := fun y : K => Complex.exp ((⟪y, w2⟫ : ℝ) * Complex.I))]
  have hc1 : ∫ t : ℝ, Complex.exp ((t * w1 : ℝ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-(w1 : ℂ) ^ 2 / 2) := by
    have := charFun_gaussianReal (μ := 0) (v := 1) w1
    rw [charFun_apply_real] at this
    simpa [mul_comm, neg_div] using this
  have hc2 : ∫ y : K, Complex.exp ((⟪y, w2⟫ : ℝ) * Complex.I) ∂(stdGaussian K) =
      Complex.exp (-(‖w2‖ : ℂ) ^ 2 / 2) := by
    have := charFun_stdGaussian (E := K) w2
    rw [charFun_apply] at this
    exact this
  rw [hc1, hc2, ← Complex.exp_add]
  congr 1
  have hsq : (w1 : ℂ) ^ 2 + (‖w2‖ : ℂ) ^ 2 = (‖w‖ : ℂ) ^ 2 := by exact_mod_cast hw_split
  linear_combination -hsq / 2

/-- `γ(A) = ∫ v, γ_K({y ∈ K | v • u + y ∈ A}) dγ₁(v)` for any unit vector `u`. -/
lemma stdGaussian_real_split {u : E} (hu : ‖u‖ = 1) {A : Set E} (hA : MeasurableSet A) :
    let K : Submodule ℝ E := (ℝ ∙ u)ᗮ
    (stdGaussian E).real A =
      ∫ v : ℝ, (stdGaussian K).real {y : K | v • u + y.1 ∈ A} ∂(gaussianReal 0 1) := by
  intro K
  have hmap := stdGaussian_map_split hu
  have hφ : Measurable (fun p : ℝ × K => p.1 • u + p.2.1) := by fun_prop
  have h1 : (stdGaussian E).real A =
      ((gaussianReal 0 1).prod (stdGaussian K)).real ((fun p : ℝ × K => p.1 • u + p.2.1) ⁻¹' A) := by
    rw [← hmap, map_measureReal_apply hφ hA]
  rw [h1, Measure.real, Measure.prod_apply (hA.preimage hφ)]
  have hmeas : Measurable fun v : ℝ =>
      ((stdGaussian K) (Prod.mk v ⁻¹' ((fun p : ℝ × K => p.1 • u + p.2.1) ⁻¹' A))).toReal :=
    (measurable_measure_prodMk_left (hA.preimage hφ)).ennreal_toReal
  have hint : Integrable (fun v : ℝ =>
      (stdGaussian K).real {y : K | v • u + y.1 ∈ A}) (gaussianReal 0 1) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hlin : ∫⁻ v : ℝ, (stdGaussian K) (Prod.mk v ⁻¹' ((fun p : ℝ × K => p.1 • u + p.2.1) ⁻¹' A))
      ∂(gaussianReal 0 1) =
      ∫⁻ v : ℝ, ENNReal.ofReal ((stdGaussian K).real {y : K | v • u + y.1 ∈ A})
      ∂(gaussianReal 0 1) := by
    refine lintegral_congr fun v => ?_
    change _ = ENNReal.ofReal ((stdGaussian K) _).toReal
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]

lemma stdGaussian_real_inner_Iic {u : E} (hu : ‖u‖ = 1) (c : ℝ) :
    (stdGaussian E).real {x : E | ⟪u, x⟫ ≤ c} = Phi c := by
  have hm : MeasurableSet {x : E | ⟪u, x⟫ ≤ c} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const |>.measurableSet
  have hmap := stdGaussian_map_split hu
  have hφ : Measurable (fun p : ℝ × (ℝ ∙ u)ᗮ => p.1 • u + p.2.1) := by fun_prop
  rw [← hmap, map_measureReal_apply hφ hm]
  have hset : (fun p : ℝ × (ℝ ∙ u)ᗮ => p.1 • u + p.2.1) ⁻¹' {x : E | ⟪u, x⟫ ≤ c} =
      Iic c ×ˢ Set.univ := by
    ext ⟨v, y⟩
    have h0 : ⟪u, y.1⟫ = 0 := y.2 u (Submodule.mem_span_singleton_self u)
    simp [inner_add_right, real_inner_smul_right, hu, h0]
  rw [hset, Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl

lemma stdGaussian_real_inner_Ioi {u : E} (hu : ‖u‖ = 1) (c : ℝ) :
    (stdGaussian E).real {x : E | c < ⟪u, x⟫} = 1 - Phi c := by
  have hm : MeasurableSet {x : E | ⟪u, x⟫ ≤ c} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const |>.measurableSet
  have : {x : E | c < ⟪u, x⟫} = {x : E | ⟪u, x⟫ ≤ c}ᶜ := by ext x; simp
  rw [this, probReal_compl_eq_one_sub hm, stdGaussian_real_inner_Iic hu c]

end LastClose

module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Joined.G4Half.Iso
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Concentration of Lipschitz functions: by isoperimetry the function has the law of an
`L`-Lipschitz monotone function of one normal variable. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped NNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normal quantile transform of a law. -/
noncomputable def quant (ν : Measure ℝ) (z : ℝ) : ℝ := sInf {a | Phi z ≤ cdf ν a}

section quantile
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma quant_le_iff (z a : ℝ) : quant ν z ≤ a ↔ Phi z ≤ cdf ν a := by
  have hbdd : BddBelow {a | Phi z ≤ cdf ν a} := by
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds (Phi_pos z))).exists
    refine ⟨b, fun a ha ↦ ?_⟩
    by_contra h
    exact absurd (ha.trans ((monotone_cdf ν) (not_le.1 h).le)) (not_le.2 hb)
  have hne : {a | Phi z ≤ cdf ν a}.Nonempty := by
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds (Phi_lt_one z))).exists
    exact ⟨b, hb.le⟩
  refine ⟨fun h ↦ ?_, fun h ↦ csInf_le hbdd h⟩
  have h1 : Tendsto (cdf ν) (𝓝[>] a) (𝓝 (cdf ν a)) :=
    ((cdf ν).right_continuous a).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨c, hc, hcb⟩ := (csInf_lt_iff hbdd hne).1 (h.trans_lt hb)
  exact le_trans hc ((monotone_cdf ν) hcb.le)

lemma monotone_quant : Monotone (quant ν) := fun x y h ↦
  (quant_le_iff x _).2 ((strictMono_Phi.monotone h).trans ((quant_le_iff y _).1 le_rfl))

lemma map_quant : (gaussianReal 0 1).map (quant ν) = ν := by
  have hm : Measurable (quant ν) := monotone_quant.measurable
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (quant ν)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.eq_of_cdf
  ext a
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  have e : quant ν ⁻¹' Iic a = {z | Phi z ≤ cdf ν a} := by
    ext z; exact quant_le_iff z a
  rw [e]
  rcases (cdf_nonneg ν a).eq_or_lt with h0 | h0
  · have : {z | Phi z ≤ cdf ν a} = ∅ := by
      ext z; simp [← h0, Phi_pos z]
    rw [this, ← h0]; simp
  rcases (cdf_le_one ν a).eq_or_lt with h1 | h1
  · have : {z | Phi z ≤ cdf ν a} = univ := by
      ext z; simp [h1, (Phi_lt_one z).le]
    rw [this, h1]; simp
  · have : {z | Phi z ≤ cdf ν a} = Iic (probit (cdf ν a)) := by
      ext z; exact (le_probit_iff h0 h1).symm
    rw [this]; exact Phi_probit h0 h1

end quantile

lemma cdf_map_eq {F : E → ℝ} (hF : Continuous F) (a : ℝ) :
    cdf ((stdGaussian E).map F) a = (stdGaussian E).real {x | F x ≤ a} := by
  have : IsProbabilityMeasure ((stdGaussian E).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).2 inferInstance
  rw [cdf_eq_real, map_measureReal_apply hF.measurable measurableSet_Iic]; rfl

lemma quant_add_le {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (z : ℝ) {t : ℝ} (ht : 0 < t) :
    quant ((stdGaussian E).map F) (z + t) ≤ quant ((stdGaussian E).map F) z + L * t := by
  have : IsProbabilityMeasure ((stdGaussian E).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.continuous.measurable.aemeasurable).2 inferInstance
  set T := quant ((stdGaussian E).map F) z with hT
  rw [quant_le_iff, cdf_map_eq hF.continuous]
  have h1 : Phi z ≤ (stdGaussian E).real {x | F x ≤ T} := by
    rw [← cdf_map_eq hF.continuous, ← quant_le_iff]
  refine (iso (isClosed_le hF.continuous continuous_const) ht h1).trans (measureReal_mono ?_)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
  have h2 := hF.dist_le_mul x y
  rw [Real.dist_eq] at h2
  have h3 : (L : ℝ) * dist x y ≤ L * t := mul_le_mul_of_nonneg_left hxy.le L.2
  have h4 : F y ≤ T := hy
  simp only [mem_ofPred_eq]
  linarith [le_abs_self (F x - F y)]

lemma abs_quant_sub {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (x y : ℝ) :
    |quant ((stdGaussian E).map F) x - quant ((stdGaussian E).map F) y| ≤ L * |x - y| := by
  have : IsProbabilityMeasure ((stdGaussian E).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.continuous.measurable.aemeasurable).2 inferInstance
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (not_le.1 h).le
  rw [abs_of_nonneg (sub_nonneg.2 (monotone_quant h)), abs_of_nonneg (sub_nonneg.2 h)]
  rcases h.eq_or_lt with rfl | h
  · simp
  · have := quant_add_le hF y (t := x - y) (by linarith)
    rw [add_sub_cancel] at this; linarith

lemma integrable_exp_quant {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (c : ℝ) :
    Integrable (fun z ↦ rexp (c * quant ((stdGaussian E).map F) z)) (gaussianReal 0 1) := by
  have : IsProbabilityMeasure ((stdGaussian E).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.continuous.measurable.aemeasurable).2 inferInstance
  set T := quant ((stdGaussian E).map F)
  have hm : Measurable T := monotone_quant.measurable
  have h1 : Integrable (fun z : ℝ ↦ rexp ((|c| * L) * |z|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun z : ℝ ↦ z) (integrable_exp_mul_gaussianReal _)
      (integrable_exp_mul_gaussianReal _)
  refine (h1.const_mul (rexp (|c| * |T 0|))).mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
  have h2 := abs_quant_sub hF z 0
  rw [sub_zero] at h2
  have h3 : |T z| ≤ |T 0| + L * |z| := by
    have := abs_sub_abs_le_abs_sub (T z) (T 0); linarith
  calc c * T z ≤ |c * T z| := le_abs_self _
    _ = |c| * |T z| := abs_mul _ _
    _ ≤ |c| * (|T 0| + L * |z|) := by gcongr
    _ = _ := by ring

/-- **Concentration.** -/
theorem concentration {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (c : ℝ) :
    Integrable (fun x ↦ rexp (c * (F x - ∫ y, F y ∂(stdGaussian E)))) (stdGaussian E) ∧
    ∫ x, rexp (c * (F x - ∫ y, F y ∂(stdGaussian E))) ∂(stdGaussian E) ≤
      rexp (c ^ 2 * (L : ℝ) ^ 2) := by
  have hFm := hF.continuous.measurable
  have : IsProbabilityMeasure ((stdGaussian E).map F) :=
    (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance
  set T := quant ((stdGaussian E).map F) with hT
  have hTm : Measurable T := monotone_quant.measurable
  set g := gaussianReal 0 1 with hg
  have hlaw : g.map T = (stdGaussian E).map F := map_quant
  have hint : ∀ c : ℝ, Integrable (fun x ↦ rexp (c * F x)) (stdGaussian E) := by
    intro c
    have h1 : Integrable (fun y : ℝ ↦ rexp (c * y)) (g.map T) :=
      (integrable_map_measure (by fun_prop) hTm.aemeasurable).2 (integrable_exp_quant hF c)
    rw [hlaw] at h1
    exact (integrable_map_measure (by fun_prop) hFm.aemeasurable).1 h1
  have hval : ∀ c : ℝ, ∫ x, rexp (c * F x) ∂(stdGaussian E) = ∫ z, rexp (c * T z) ∂g := by
    intro c
    have h1 := integral_map (μ := g) hTm.aemeasurable (f := fun y : ℝ ↦ rexp (c * y)) (by fun_prop)
    have h2 := integral_map (μ := stdGaussian E) hFm.aemeasurable
      (f := fun y : ℝ ↦ rexp (c * y)) (by fun_prop)
    rw [← h1, hlaw, h2]
  have hFi : Integrable F (stdGaussian E) := by
    have h1 := integrable_pow_of_integrable_exp_mul (X := F) (μ := stdGaussian E) one_ne_zero
      (hint 1) (hint (-1)) 1
    simpa using h1
  set m := ∫ y, F y ∂(stdGaussian E)
  have e : ∀ x, rexp (c * (F x - m)) = rexp (-c * m) * rexp (c * F x) := by
    intro x; rw [← exp_add]; congr 1; ring
  simp only [e]
  refine ⟨(hint c).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hJ : rexp (-c * m) ≤ ∫ x, rexp (-c * F x) ∂(stdGaussian E) := by
    have := convexOn_exp.map_integral_le (μ := stdGaussian E) (f := fun x ↦ -c * F x)
      continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
      (hFi.const_mul _) (hint (-c))
    have e1 : ∫ x, -c * F x ∂(stdGaussian E) = -c * m := integral_const_mul _ _
    rw [← e1]; exact this
  set A := ∫ z, rexp (c * T z) ∂g
  set B := ∫ z, rexp (-c * T z) ∂g
  have hA0 : 0 ≤ A := integral_nonneg fun z ↦ (exp_pos _).le
  have h1 : rexp (-c * m) * ∫ x, rexp (c * F x) ∂(stdGaussian E) ≤ B * A := by
    rw [hval c]; refine mul_le_mul_of_nonneg_right ?_ hA0
    exact hJ.trans (hval (-c)).le
  refine h1.trans ?_
  have iT := integrable_exp_quant hF
  have iZ : ∀ b : ℝ, Integrable (fun z : ℝ ↦ rexp (b * z)) g := integrable_exp_mul_gaussianReal
  have h2 : ∫ p : ℝ × ℝ, (rexp (c * T p.1) * rexp (-c * T p.2) +
      rexp (-c * T p.1) * rexp (c * T p.2)) ∂(g.prod g) = A * B + B * A := by
    rw [integral_add ((iT c).mul_prod (iT (-c))) ((iT (-c)).mul_prod (iT c)),
      integral_prod_mul (fun z ↦ rexp (c * T z)) (fun z ↦ rexp (-c * T z)),
      integral_prod_mul (fun z ↦ rexp (-c * T z)) (fun z ↦ rexp (c * T z))]
  set b : ℝ := c * L with hb
  have hv : ∀ b : ℝ, ∫ z, rexp (b * z) ∂g = rexp (b ^ 2 / 2) := by
    intro b
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) b
    simpa [mgf] using this
  have h3 : ∫ p : ℝ × ℝ, (rexp (b * p.1) * rexp (-b * p.2) +
      rexp (-b * p.1) * rexp (b * p.2)) ∂(g.prod g) = 2 * rexp (b ^ 2) := by
    rw [integral_add ((iZ b).mul_prod (iZ (-b))) ((iZ (-b)).mul_prod (iZ b)),
      integral_prod_mul (fun z ↦ rexp (b * z)) (fun z ↦ rexp (-b * z)),
      integral_prod_mul (fun z ↦ rexp (-b * z)) (fun z ↦ rexp (b * z)), hv, hv, neg_sq,
      ← exp_add, add_halves]
    ring
  have h4 : A * B + B * A ≤ 2 * rexp (b ^ 2) := by
    rw [← h2, ← h3]
    refine integral_mono (((iT c).mul_prod (iT (-c))).add ((iT (-c)).mul_prod (iT c)))
      (((iZ b).mul_prod (iZ (-b))).add ((iZ (-b)).mul_prod (iZ b))) fun p ↦ ?_
    have hc : ∀ u v : ℝ, rexp u * rexp (-v) + rexp (-u) * rexp v = 2 * cosh (u - v) := by
      intro u v; rw [cosh_eq, ← exp_add, ← exp_add]; ring_nf
    simp only [neg_mul, hc]
    have : cosh (c * T p.1 - c * T p.2) ≤ cosh (b * p.1 - b * p.2) := by
      rw [cosh_le_cosh, ← mul_sub, ← mul_sub, abs_mul, abs_mul, hb, abs_mul, NNReal.abs_eq,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_quant_sub hF _ _) (abs_nonneg _)
    linarith
  rw [hb, mul_pow] at h4
  linarith

/-- With the constant of the rotation argument. -/
theorem concentration_pi {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (c : ℝ) :
    ∫ x, rexp (c * (F x - ∫ y, F y ∂(stdGaussian E))) ∂(stdGaussian E) ≤
      rexp (π ^ 2 * c ^ 2 * (L : ℝ) ^ 2 / 8) := by
  refine (concentration hF c).2.trans (exp_le_exp.2 ?_)
  have h1 : 9 ≤ π ^ 2 := by nlinarith [pi_gt_three]
  have h2 : 0 ≤ c ^ 2 * (L : ℝ) ^ 2 := by positivity
  nlinarith

end HalfBound

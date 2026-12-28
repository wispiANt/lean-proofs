module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Pairs of standard Gaussian vectors with scalar correlation. The joint law depends only on
the correlation, and the averaging operators satisfy `‖T_λ φ‖² = ⟨φ, T_{λ²} φ⟩`. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Diffuse.PriceNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `(X, Y)` is a pair of standard Gaussian vectors with correlation `c • I`. -/
structure IsPair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → E) (c : ℝ) : Prop where
  mX : Measurable X
  mY : Measurable Y
  cf : ∀ u v : E, ∫ ω, Complex.exp (((⟪X ω, u⟫ + ⟪Y ω, v⟫ : ℝ) : ℂ) * Complex.I) ∂μ =
    Complex.exp (-((‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * c * ⟪u, v⟫ : ℝ) : ℂ) / 2)

section pair
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {X Y : Ω → E} {X' Y' : Ω' → E} {c : ℝ}

/-- The joint law depends only on `c`. -/
lemma IsPair.map_eq (h : IsPair μ X Y c) (h' : IsPair μ' X' Y' c) :
    μ.map (fun ω ↦ (X ω, Y ω)) = μ'.map (fun ω ↦ (X' ω, Y' ω)) := by
  have hm := h.mX.prodMk h.mY
  have hm' := h'.mX.prodMk h'.mY
  have : IsProbabilityMeasure (μ.map (fun ω ↦ (X ω, Y ω))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ'.map (fun ω ↦ (X' ω, Y' ω))) :=
    (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFunDual
  ext L
  set u := (InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E E)) with hu
  set v := (InnerProductSpace.toDual ℝ E).symm (L.comp (.inr ℝ E E)) with hv
  have e : ∀ p : E × E, L p = ⟪p.1, u⟫ + ⟪p.2, v⟫ := by
    intro p
    rw [real_inner_comm, real_inner_comm v, hu, hv, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add]
    simp
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), integral_map hm'.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [e]
  rw [h.cf, h'.cf]

lemma IsPair.integral_eq (h : IsPair μ X Y c) (h' : IsPair μ' X' Y' c) {F : E × E → ℝ}
    (hF : Measurable F) : ∫ ω, F (X ω, Y ω) ∂μ = ∫ ω, F (X' ω, Y' ω) ∂μ' := by
  rw [← integral_map (h.mX.prodMk h.mY).aemeasurable hF.aestronglyMeasurable, h.map_eq h',
    integral_map (h'.mX.prodMk h'.mY).aemeasurable hF.aestronglyMeasurable]

lemma IsPair.fst (h : IsPair μ X Y c) : MeasurePreserving X μ (stdGaussian E) := by
  refine ⟨h.mX, ?_⟩
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff h.mX.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map h.mX.aemeasurable (by fun_prop), charFun_stdGaussian]
  have := h.cf t 0
  simp only [inner_zero_right, add_zero, norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at this
  rw [this]; push_cast; rfl

lemma IsPair.symm (h : IsPair μ X Y c) : IsPair μ Y X c := by
  refine ⟨h.mY, h.mX, fun u v ↦ ?_⟩
  have := h.cf v u
  rw [real_inner_comm, add_comm (‖u‖ ^ 2), ← this]
  simp only [add_comm]

lemma IsPair.snd (h : IsPair μ X Y c) : MeasurePreserving Y μ (stdGaussian E) := h.symm.fst

lemma IsPair.integrable (h : IsPair μ X Y c) {φ ψ : E → ℝ} (hφ : MemLp φ 2 (stdGaussian E))
    (hψ : MemLp ψ 2 (stdGaussian E)) : Integrable (fun ω ↦ φ (X ω) * ψ (Y ω)) μ :=
  (hφ.comp_measurePreserving h.fst).integrable_mul (hψ.comp_measurePreserving h.snd)

end pair

/-- Cauchy–Schwarz for squares. -/
lemma cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ : Ω → ℝ} (hφ : MemLp φ 2 μ)
    (hψ : MemLp ψ 2 μ) : (∫ x, φ x * ψ x ∂μ) ^ 2 ≤ (∫ x, φ x ^ 2 ∂μ) * ∫ x, ψ x ^ 2 ∂μ := by
  have h1 := hφ.integrable_sq
  have h2 := hψ.integrable_sq
  have h3 : Integrable (fun x ↦ φ x * ψ x) μ := hφ.integrable_mul hψ
  have h : ∀ t : ℝ, 0 ≤ (∫ x, φ x ^ 2 ∂μ) * (t * t) + 2 * (∫ x, φ x * ψ x ∂μ) * t +
      ∫ x, ψ x ^ 2 ∂μ := by
    intro t
    have e : ∫ x, (t * φ x + ψ x) ^ 2 ∂μ = (∫ x, φ x ^ 2 ∂μ) * (t * t) +
        2 * (∫ x, φ x * ψ x ∂μ) * t + ∫ x, ψ x ^ 2 ∂μ := by
      have e1 : ∀ x, (t * φ x + ψ x) ^ 2 = (t * t) * φ x ^ 2 + (2 * t) * (φ x * ψ x) + ψ x ^ 2 :=
        fun x ↦ by ring
      simp only [e1]
      have i1 : Integrable (fun x ↦ (t * t) * φ x ^ 2 + (2 * t) * (φ x * ψ x)) μ :=
        (h1.const_mul _).add (h3.const_mul _)
      rw [integral_add i1 h2, integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun x ↦ sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- The averaging operator with correlation `c`. -/
noncomputable def T (c : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  ∫ y, φ (c • x + √(1 - c ^ 2) • y) ∂(stdGaussian E)

lemma charFun_shift (w : E) : ∫ x : E, Complex.exp (((⟪x, w⟫ : ℝ) : ℂ) * Complex.I) ∂(stdGaussian E)
    = Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [← charFun_apply, charFun_stdGaussian]; push_cast; rfl

lemma isPair_basic {c : ℝ} (hc : c ^ 2 ≤ 1) :
    IsPair ((stdGaussian E).prod (stdGaussian E)) (fun p ↦ p.1)
      (fun p ↦ c • p.1 + √(1 - c ^ 2) • p.2) c := by
  refine ⟨measurable_fst, by fun_prop, fun u v ↦ ?_⟩
  have e : ∀ p : E × E, Complex.exp (((⟪p.1, u⟫ + ⟪c • p.1 + √(1 - c ^ 2) • p.2, v⟫ : ℝ) : ℂ) *
      Complex.I) = Complex.exp (((⟪p.1, u + c • v⟫ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((⟪p.2, √(1 - c ^ 2) • v⟫ : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add]; congr 1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : E ↦ Complex.exp (((⟪x, u + c • v⟫ : ℝ) : ℂ) * Complex.I))
    (fun x : E ↦ Complex.exp (((⟪x, √(1 - c ^ 2) • v⟫ : ℝ) : ℂ) * Complex.I)),
    charFun_shift, charFun_shift, ← Complex.exp_add]
  congr 1
  have : ‖u + c • v‖ ^ 2 + ‖√(1 - c ^ 2) • v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * c * ⟪u, v⟫ := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
      norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, sq_sqrt (by linarith)]
    ring
  rw [← this]; push_cast; ring

lemma isPair_square {c : ℝ} (hc : c ^ 2 ≤ 1) :
    IsPair ((stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E)))
      (fun p ↦ c • p.1 + √(1 - c ^ 2) • p.2.1) (fun p ↦ c • p.1 + √(1 - c ^ 2) • p.2.2)
      (c ^ 2) := by
  refine ⟨by fun_prop, by fun_prop, fun u v ↦ ?_⟩
  set s := √(1 - c ^ 2) with hs
  have e : ∀ p : E × E × E, Complex.exp (((⟪c • p.1 + s • p.2.1, u⟫ + ⟪c • p.1 + s • p.2.2, v⟫ : ℝ)
      : ℂ) * Complex.I) = Complex.exp (((⟪p.1, c • u + c • v⟫ : ℝ) : ℂ) * Complex.I) *
        (fun q : E × E ↦ Complex.exp (((⟪q.1, s • u⟫ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((⟪q.2, s • v⟫ : ℝ) : ℂ) * Complex.I)) p.2 := by
    intro p
    simp only [← Complex.exp_add]; congr 1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : E ↦ Complex.exp (((⟪x, c • u + c • v⟫ : ℝ) : ℂ) * Complex.I))
    (fun q : E × E ↦ Complex.exp (((⟪q.1, s • u⟫ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((⟪q.2, s • v⟫ : ℝ) : ℂ) * Complex.I)),
    integral_prod_mul (fun x : E ↦ Complex.exp (((⟪x, s • u⟫ : ℝ) : ℂ) * Complex.I))
      (fun x : E ↦ Complex.exp (((⟪x, s • v⟫ : ℝ) : ℂ) * Complex.I)),
    charFun_shift, charFun_shift, charFun_shift, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have : ‖c • u + c • v‖ ^ 2 + (‖s • u‖ ^ 2 + ‖s • v‖ ^ 2) =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * c ^ 2 * ⟪u, v⟫ := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_smul_left, norm_smul, norm_smul,
      norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs,
      sq_abs, hs, sq_sqrt (by linarith)]
    ring
  rw [← this]; push_cast; ring

variable {φ ψ : E → ℝ} {c : ℝ}

lemma measurable_T (hφ : Measurable φ) (c : ℝ) : Measurable (T c φ) := by
  have h : StronglyMeasurable (Function.uncurry fun x y : E ↦ φ (c • x + √(1 - c ^ 2) • y)) :=
    (hφ.comp (by fun_prop : Measurable fun p : E × E ↦
      c • p.1 + √(1 - c ^ 2) • p.2)).stronglyMeasurable
  exact h.integral_prod_right.measurable

/-- `E φ(X) ψ(Y) = ⟨φ, T_c ψ⟩`. -/
lemma integral_mul_T (hc : c ^ 2 ≤ 1) (hφ : MemLp φ 2 (stdGaussian E))
    (hψ : MemLp ψ 2 (stdGaussian E)) :
    ∫ p : E × E, φ p.1 * ψ (c • p.1 + √(1 - c ^ 2) • p.2) ∂((stdGaussian E).prod (stdGaussian E))
      = ∫ x, φ x * T c ψ x ∂(stdGaussian E) := by
  rw [integral_prod _ ((isPair_basic hc).integrable hφ hψ)]
  simp only [integral_const_mul]; rfl

lemma T_sq (hc : c ^ 2 ≤ 1) (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E)) :
    MemLp (T c φ) 2 (stdGaussian E) ∧
    ∫ x, T c φ x ^ 2 ∂(stdGaussian E) = ∫ x, φ x * T (c ^ 2) φ x ∂(stdGaussian E) := by
  have hi := (isPair_square (E := E) hc).integrable hφ hφ
  have e : ∀ x : E, ∫ q : E × E, φ (c • x + √(1 - c ^ 2) • q.1) * φ (c • x + √(1 - c ^ 2) • q.2)
      ∂((stdGaussian E).prod (stdGaussian E)) = T c φ x ^ 2 := by
    intro x
    rw [integral_prod_mul (fun y ↦ φ (c • x + √(1 - c ^ 2) • y))
      (fun y ↦ φ (c • x + √(1 - c ^ 2) • y)), pow_two (T c φ x)]; rfl
  have hi2 := hi.integral_prod_left
  simp only [e] at hi2
  refine ⟨(memLp_two_iff_integrable_sq (measurable_T hm c).aestronglyMeasurable).2 hi2, ?_⟩
  have hc2 : (c ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  rw [← integral_mul_T hc2 hφ hφ]
  have h1 := (isPair_square (E := E) hc).integral_eq (isPair_basic hc2)
    (F := fun p ↦ φ p.1 * φ p.2) (by fun_prop)
  simp only at h1
  rw [← h1, integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (e x).symm)

/-- One squaring step. -/
lemma T_step (hc : c ^ 2 ≤ 1) (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E)) :
    (∫ x, T c φ x ^ 2 ∂(stdGaussian E)) ^ 2 ≤
      (∫ x, φ x ^ 2 ∂(stdGaussian E)) * ∫ x, T (c ^ 2) φ x ^ 2 ∂(stdGaussian E) := by
  have hc2 : (c ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  rw [(T_sq hc hm hφ).2]
  exact cs hφ (T_sq hc2 hm hφ).1

end Diffuse.PriceNoise

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Joined.G4Half.Half
public import Joined.G4Half.HeatCont
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Scores of moved sets: positivity, the gradient bound `|∇U| ≤ 1/√(1-s)`, the sign of the sum. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

/-! ### A half-line maximizes the first moment -/

lemma tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h2 : ∀ᶠ x : ℝ in atTop, phi x ≤ rexp (-x) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [phi_eq]
    have h3 : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [one_le_sqrt]; nlinarith [pi_gt_three])
    calc _ ≤ 1 * rexp (-x ^ 2 / 2) := by gcongr
      _ ≤ rexp (-x) := by rw [one_mul, exp_le_exp]; nlinarith
  exact squeeze_zero' (Eventually.of_forall fun x ↦ (phi_pos x).le) h2 (tendsto_exp_neg_atTop_nhds_zero)

lemma integrable_mul_phi : Integrable fun x : ℝ ↦ x * phi x := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [phi_eq]
  rw [show -(1 / 2) * x ^ 2 = -x ^ 2 / 2 by ring]; ring

lemma first_moment (a : ℝ) : ∫ x in Ioi (-a), (x + a) * phi x = phi a + a * Phi a := by
  have h1 : ∫ x in Ioi (-a), x * phi x = phi a := by
    have hd : ∀ x ∈ Ici (-a), HasDerivAt (fun x ↦ -phi x) (x * phi x) x := fun x _ ↦
      (hasDerivAt_phi x).neg.congr_deriv (by ring)
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hd integrable_mul_phi.integrableOn
      (by simpa using tendsto_phi_atTop.neg)
    rw [this, phi_neg]; ring
  have h2 : ∫ x in Ioi (-a), phi x = Phi a := by
    have h3 := gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero (Ioi (-a))
    have h4 : (gaussianReal 0 1).real (Ioi (-a)) = Phi a := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
      change 1 - Phi (-a) = _
      rw [Phi_neg]; ring
    rw [← h4, Measure.real, h3, ENNReal.toReal_ofReal
      (integral_nonneg fun t ↦ gaussianPDFReal_nonneg 0 1 t)]
    rfl
  simp only [add_mul]
  rw [integral_add integrable_mul_phi.integrableOn (integrable_phi.integrableOn.const_mul a), h1,
    integral_const_mul, h2]

lemma integral_pos_part (a : ℝ) :
    Integrable (fun x : ℝ ↦ max (x + a) 0) (gaussianReal 0 1) ∧
      ∫ x, max (x + a) 0 ∂(gaussianReal 0 1) = phi a + a * Phi a := by
  constructor
  · have h : Integrable (fun x : ℝ ↦ x + a) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 1).integrable (by simp)).add (integrable_const a)
    exact h.pos_part
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← first_moment,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul]
    by_cases hx : x ∈ Ioi (-a)
    · rw [indicator_of_mem hx, max_eq_left (by have : -a < x := hx; linarith), mul_comm]; rfl
    · rw [indicator_of_notMem hx, max_eq_right (by have : x ≤ -a := by simpa using hx
                                                   linarith), mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma map_inner {v : E} (hv : ‖v‖ = 1) :
    (stdGaussian E).map (fun z ↦ ⟪v, z⟫) = gaussianReal 0 1 := by
  have : IsProbabilityMeasure ((stdGaussian E).map (fun z ↦ ⟪v, z⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h := charFun_stdGaussian (t • v)
  rw [charFun_apply] at h
  have e : ∀ z : E, Complex.exp (t * (⟪v, z⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪z, t • v⟫ : ℝ) * Complex.I) := by
    intro z; rw [real_inner_smul_right, real_inner_comm z v]; push_cast; rfl
  simp_rw [e]
  rw [h, norm_smul, hv, mul_one, norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  congr 1; push_cast; ring

/-- Bathtub bound for the first moment. -/
lemma moment_le {f : E → ℝ} (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1)
    {a : ℝ} (ha : ∫ z, f z ∂(stdGaussian E) = Phi a) {v : E} (hv : ‖v‖ = 1) :
    ∫ z, f z * ⟪v, z⟫ ∂(stdGaussian E) ≤ phi a := by
  have hiv : Integrable (fun z : E ↦ ⟪v, z⟫) (stdGaussian E) := by
    have h2 : Integrable (fun x : ℝ ↦ x) ((stdGaussian E).map (fun z ↦ ⟪v, z⟫)) := by
      rw [map_inner hv]; exact (memLp_id_gaussianReal 1).integrable (by simp)
    exact (integrable_map_measure (g := fun x : ℝ ↦ x) (f := fun z : E ↦ ⟪v, z⟫) (by fun_prop)
      (by fun_prop)).1 h2
  have hbd : ∀ {g : E → ℝ}, Integrable g (stdGaussian E) →
      Integrable (fun z ↦ f z * g z) (stdGaussian E) := fun hg ↦
    hg.bdd_mul (c := 1) hf.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [norm_eq_abs, abs_of_nonneg (h0 y)]; exact h1 y)
  have hfi : Integrable f (stdGaussian E) := by simpa using hbd (integrable_const 1)
  have h2 : ∫ z, f z * (⟪v, z⟫ + a) ∂(stdGaussian E) ≤
      ∫ z, max (⟪v, z⟫ + a) 0 ∂(stdGaussian E) := by
    have hi : Integrable (fun z : E ↦ ⟪v, z⟫ + a) (stdGaussian E) := hiv.add (integrable_const a)
    refine integral_mono (hbd hi) hi.pos_part fun z ↦ ?_
    simp only
    calc f z * (⟪v, z⟫ + a) ≤ f z * max (⟪v, z⟫ + a) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (h0 z)
      _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) (h1 z)
  have h3 : ∫ z, max (⟪v, z⟫ + a) 0 ∂(stdGaussian E) = phi a + a * Phi a := by
    rw [← (integral_pos_part a).2, ← map_inner hv, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add] at h2
  rw [integral_add (hbd hiv) (hfi.mul_const a), integral_mul_const, ha, h3] at h2
  linarith

section gradient
variable {f : E → ℝ}

lemma D1_eq {s : ℝ} (hs : 0 < s) (x v : E) :
    D1 f s x v = (√s)⁻¹ * ∫ z, f (x + √s • z) * ⟪v, z⟫ ∂(stdGaussian E) := by
  have h := integral_shift_scale (fun y ↦ f y * (⟪v, y - x⟫ / s)) x hs
  have hq : 0 < √s := sqrt_pos.2 hs
  simp only [add_sub_cancel_left, real_inner_smul_right] at h
  unfold D1 Diffuse.PriceNoise.ker
  rw [← integral_const_mul]
  have e : ∫ z, (√s)⁻¹ * (f (x + √s • z) * ⟪v, z⟫) ∂(stdGaussian E) =
      ∫ z, f (x + √s • z) * (√s * ⟪v, z⟫ / s) ∂(stdGaussian E) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only
    have : √s / s = (√s)⁻¹ := by
      rw [div_eq_iff hs.ne', inv_mul_eq_div, eq_div_iff hq.ne', mul_self_sqrt hs.le]
    rw [mul_div_right_comm, this]; ring
  rw [e, h, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)

lemma G_le (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) {s : ℝ} (hs : 0 < s)
    {x : E} (hp : 0 < heat f s x) (hp1 : heat f s x < 1) (v : E) :
    G f s x v ≤ (√s)⁻¹ * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 := moment_le (f := fun z ↦ f (x + √s • z)) (hf.comp (by fun_prop)) (fun _ ↦ h0 _)
    (fun _ ↦ h1 _) (a := V f s x) (by rw [V, Phi_probit hp hp1]; rfl) hu
  have h3 : G f s x (‖v‖⁻¹ • v) ≤ (√s)⁻¹ := by
    rw [G, D1_eq hs, div_le_iff₀ (phi_pos _)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [G_smul, inv_mul_le_iff₀ hn] at h3
  linarith

/-- The gradient bound. -/
lemma sum_G_sq_le (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) {s : ℝ}
    (hs : 0 < s) {x : E} (hp : 0 < heat f s x) (hp1 : heat f s x < 1)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∑ j, G f s x (b j) ^ 2 ≤ 1 / s := by
  classical
  set w : E := ∑ j, G f s x (b j) • b j with hw
  have hlin : ∀ t : Finset ι, G f s x (∑ j ∈ t, G f s x (b j) • b j) =
      ∑ j ∈ t, G f s x (b j) ^ 2 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, G_add hf h0 h1 hs, ih, G_smul]; ring
  have hG := hlin Finset.univ
  have hnorm : ‖w‖ ^ 2 = ∑ j, G f s x (b j) ^ 2 := by
    rw [← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [hw, inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
    · intro i _ hi
      rw [real_inner_smul_right, b.orthonormal.2 hi.symm, mul_zero]
    · simp
  have h2 := G_le hf h0 h1 hs hp hp1 w
  rw [← hw, ← hnorm] at hG
  rw [hG] at h2
  rw [← hnorm]
  have h3 : ‖w‖ ≤ (√s)⁻¹ := by
    by_contra h
    push Not at h
    have : 0 < ‖w‖ := lt_trans (by positivity) h
    nlinarith
  calc ‖w‖ ^ 2 ≤ ((√s)⁻¹) ^ 2 := by gcongr
    _ = 1 / s := by rw [inv_pow, sq_sqrt hs.le, one_div]

end gradient

/-! ### Indicators -/

/-- The indicator of a set as a real function. -/
noncomputable def ind (A : Set E) : E → ℝ := A.indicator fun _ ↦ 1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
lemma ind_nonneg (A : Set E) (y : E) : 0 ≤ ind A y := indicator_nonneg (fun _ _ ↦ zero_le_one) _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
lemma ind_le_one (A : Set E) (y : E) : ind A y ≤ 1 := by
  unfold ind; by_cases h : y ∈ A <;> simp [h]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_ind {A : Set E} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator hA

lemma heat_ind {A : Set E} (hA : MeasurableSet A) (s : ℝ) (x : E) :
    heat (ind A) s x = (stdGaussian E).real {z | x + √s • z ∈ A} := by
  have hm : MeasurableSet {z | x + √s • z ∈ A} :=
    hA.preimage (Continuous.measurable (by fun_prop : Continuous fun z : E ↦ x + √s • z))
  rw [← integral_indicator_one hm]; rfl

lemma heat_pos {f : E → ℝ} {M : ℝ} (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    (hpos : 0 < ∫ z, f z ∂(stdGaussian E)) {s : ℝ} (hs : 0 < s) (x : E) : 0 < heat f s x := by
  refine lt_of_le_of_ne (le_heat hf h0 hM s x) fun h ↦ ?_
  rw [heat_eq f x hs] at h
  have hi : Integrable (ker f s x) := by simpa using integrable_ker_pow hf h0 hM hs x 0 0
  have h2 := (integral_eq_zero_iff_of_nonneg (ker_nonneg h0 hs x) hi).1 h.symm
  have h3 : f =ᵐ[volume] 0 := by
    filter_upwards [h2] with y hy
    have h4 : (0 : ℝ) < (2 * π * s) ^ (-(finrank ℝ E : ℝ) / 2) := by positivity
    simp only [Diffuse.PriceNoise.ker, Pi.zero_apply] at hy ⊢
    rcases mul_eq_zero.1 hy with h | h
    · exact absurd h h4.ne'
    · exact (mul_eq_zero.1 h).resolve_right (exp_pos _).ne'
  have h5 : ∫ z, f z ∂(stdGaussian E) = 0 := by
    rw [integral_stdGaussian]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3] with y hy
    simp [hy]
  linarith

lemma heat_ind_pos {A : Set E} (hA : MeasurableSet A) (h : 0 < (stdGaussian E).real A) {s : ℝ}
    (hs : 0 < s) (x : E) : 0 < heat (ind A) s x := by
  refine heat_pos (measurable_ind hA) (ind_nonneg A) (ind_le_one A) ?_ hs x
  rwa [← integral_indicator_one hA] at h

lemma heat_ind_lt_one {A : Set E} (hA : MeasurableSet A) (h : (stdGaussian E).real A < 1) {s : ℝ}
    (hs : 0 < s) (x : E) : heat (ind A) s x < 1 := by
  have h1 := heat_ind_pos hA.compl (by rw [probReal_compl_eq_one_sub hA]; linarith) hs x
  have hm : MeasurableSet {z | x + √s • z ∈ A} :=
    hA.preimage (Continuous.measurable (by fun_prop : Continuous fun z : E ↦ x + √s • z))
  rw [heat_ind hA.compl] at h1
  rw [heat_ind hA]
  have h2 := probReal_compl_eq_one_sub (μ := stdGaussian E) hm
  have e : {z | x + √s • z ∈ A}ᶜ = {z | x + √s • z ∈ Aᶜ} := rfl
  rw [e] at h2; linarith

/-- The moved sets have no zero tuple, so their scores have sum at most zero. -/
lemma sum_score_nonpos {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) {A : Set E}
    (hA : MeasurableSet A) (hno : ∀ x : ι → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0)
    (h0 : 0 < (stdGaussian E).real A) (h1 : (stdGaussian E).real A < 1) {s : ℝ} (hs : 0 < s)
    {x : ι → E} (hx : ∑ i, x i = 0) : ∑ i, V (ind A) s (x i) ≤ 0 := by
  refine no_zero_sum_le hcard (A := fun i ↦ {z | x i + √s • z ∈ A}) (fun i ↦
    hA.preimage (Continuous.measurable (by fun_prop : Continuous fun z : E ↦ x i + √s • z)))
    (fun z hz hsum ↦ ?_) fun i ↦ ?_
  · refine hno (fun i ↦ x i + √s • z i) hz ?_
    rw [Finset.sum_add_distrib, hx, ← Finset.smul_sum, hsum, smul_zero, add_zero]
  · rw [V, Phi_probit (heat_ind_pos hA h0 hs _) (heat_ind_lt_one hA h1 hs _), heat_ind hA]

end HalfBound

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Joined.LastTools.Normal

@[expose] public section

/-!
# Gaussian integrals of functions of polynomial growth; integration by parts
-/

open MeasureTheory ProbabilityTheory

namespace LastTools

/-- The standard normal law. -/
noncomputable abbrev gau : Measure ℝ := gaussianReal 0 1

lemma integrable_poly (n : ℕ) : Integrable (fun z : ℝ => (1 + |z|) ^ n) gau := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : MemLp (fun z : ℝ => z) n gau := memLp_id_gaussianReal n
  have h2 : MemLp (fun z : ℝ => 1 + ‖z‖) n gau := (memLp_const (1 : ℝ)).add h1.norm
  refine (h2.integrable_norm_pow hn.ne').congr (Filter.Eventually.of_forall fun z => ?_)
  change ‖1 + ‖z‖‖ ^ n = (1 + |z|) ^ n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma integrable_growth {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ} {n : ℕ}
    (h : ∀ z, |f z| ≤ K * (1 + |z|) ^ n) : Integrable f gau :=
  ((integrable_poly n).const_mul K).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall h)

lemma integrable_gau_iff {f : ℝ → ℝ} : Integrable f gau ↔ Integrable fun x => phi x * f x := by
  rw [gau, gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, phi_eq]

lemma integral_gau (f : ℝ → ℝ) : ∫ x, f x ∂gau = ∫ x, phi x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, phi_eq]; rfl

lemma growth_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {K : ℝ} (hK : 0 ≤ K) {n : ℕ}
    (h : ∀ x, |f' x| ≤ K * (1 + |x|) ^ n) (x : ℝ) : |f x| ≤ (|f 0| + K) * (1 + |x|) ^ (n + 1) := by
  have hb : ∀ y ∈ Set.uIcc 0 x, ‖f' y‖ ≤ K * (1 + |x|) ^ n := by
    intro y hy
    have h1 : |y| ≤ |x| := by
      have := Set.abs_sub_left_of_mem_uIcc hy; simpa using this
    refine (h y).trans ?_
    gcongr
  have h1 := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hf y).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
  have h2 : |f x| ≤ |f 0| + |f x - f 0| := by
    have := abs_add_le (f 0) (f x - f 0); rwa [add_sub_cancel] at this
  have h3 : 1 ≤ (1 + |x|) ^ (n + 1) := one_le_pow₀ (by linarith [abs_nonneg x])
  have h4 : K * (1 + |x|) ^ n * |x| ≤ K * (1 + |x|) ^ (n + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (f 0))]

/-- Gaussian integration by parts. -/
theorem gau_ibp {h h' : ℝ → ℝ} (hh : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') {K : ℝ}
    (hK : 0 ≤ K) {n : ℕ} (hb : ∀ x, |h' x| ≤ K * (1 + |x|) ^ n) :
    ∫ z, z * h z ∂gau = ∫ z, h' z ∂gau := by
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun x => (hh x).continuousAt
  have g1 := growth_of_deriv hh hK hb
  have i1 := integrable_gau_iff.1 (integrable_growth hhc g1)
  have i2 := integrable_gau_iff.1 (integrable_growth hc hb)
  have i3 : Integrable (fun z => z * h z) gau := by
    refine integrable_growth (continuous_id.mul hhc) (K := |h 0| + K) (n := n + 2) fun z => ?_
    rw [abs_mul, pow_succ (1 + |z|) (n + 1), ← mul_assoc, mul_comm |z|]
    exact mul_le_mul (g1 z) (by linarith [abs_nonneg z]) (abs_nonneg _) (by positivity)
  have i3 := integrable_gau_iff.1 i3
  rw [integral_gau, integral_gau]
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (u' := h') (v := phi)
    (v' := fun x => -(x * phi x)) (fun x _ => hh x) (fun x _ => hasDerivAt_phi x)
    (i3.neg.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (i2.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (i1.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
  have e1 : ∫ x, phi x * (x * h x) = -∫ x, h x * -(x * phi x) := by
    rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only; ring)
  rw [e1, this, neg_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

lemma one_add_abs_le (a b c z : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (w : ℝ) :
    1 + |a * w + b * c * z| ≤ (1 + |w| + |c|) * (1 + |z|) := by
  have h1 : |a * w + b * c * z| ≤ |w| + |c| * |z| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right ha (abs_nonneg w)
    have := mul_le_mul_of_nonneg_right hb (mul_nonneg (abs_nonneg c) (abs_nonneg z))
    linarith
  nlinarith [mul_nonneg (abs_nonneg w) (abs_nonneg z), abs_nonneg z, abs_nonneg c]

/-- Differentiation along the interpolation between `w` and a normal variable of variance `c²`. -/
theorem hasDerivAt_interp {g g1 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x) (hc : Continuous g1)
    {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hb : ∀ x, |g1 x| ≤ K * (1 + |x|) ^ n) (w c θ : ℝ) :
    HasDerivAt (fun t => ∫ z, g (Real.cos t * w + Real.sin t * c * z) ∂gau)
      (∫ z, g1 (Real.cos θ * w + Real.sin θ * c * z) * (-Real.sin θ * w + Real.cos θ * c * z) ∂gau)
      θ := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  set B : ℝ := 1 + |w| + |c| with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ t z : ℝ, 1 + |Real.cos t * w + Real.sin t * c * z| ≤ B * (1 + |z|) := fun t z =>
    one_add_abs_le _ _ _ _ (Real.abs_cos_le_one t) (Real.abs_sin_le_one t) w
  have key2 : ∀ t z : ℝ, |-Real.sin t * w + Real.cos t * c * z| ≤ B * (1 + |z|) := fun t z => by
    have := one_add_abs_le (-Real.sin t) (Real.cos t) c z (by rw [abs_neg]; exact Real.abs_sin_le_one t)
      (Real.abs_cos_le_one t) w
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gau) (s := Set.univ) Filter.univ_mem
    (F := fun t z => g (Real.cos t * w + Real.sin t * c * z))
    (F' := fun t z => g1 (Real.cos t * w + Real.sin t * c * z) *
      (-Real.sin t * w + Real.cos t * c * z))
    (bound := fun z => K * B ^ (n + 1) * (1 + |z|) ^ (n + 1))
    (Filter.Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun z t _ => ?_)
    ((integrable_poly _).const_mul _) (Filter.Eventually.of_forall fun z t _ => ?_)).2
  · refine integrable_growth (by fun_prop) (K := (|g 0| + K) * B ^ (n + 1)) (n := n + 1) fun z => ?_
    refine (growth_of_deriv hg hK hb _).trans ?_
    rw [mul_assoc (|g 0| + K), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (key θ z) _) (by positivity)
  · rw [Real.norm_eq_abs, abs_mul, pow_succ, pow_succ]
    calc _ ≤ (K * (B * (1 + |z|)) ^ n) * (B * (1 + |z|)) := by
          refine mul_le_mul ((hb _).trans ?_) (key2 t z) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (key t z) _) hK
      _ = _ := by rw [mul_pow]; ring
  · have h1 : HasDerivAt (fun t => Real.cos t * w + Real.sin t * c * z)
        (-Real.sin t * w + Real.cos t * c * z) t :=
      ((Real.hasDerivAt_cos t).mul_const w).add (((Real.hasDerivAt_sin t).mul_const c).mul_const z)
    exact (hg _).comp t h1

lemma affine_growth (e c z : ℝ) : 1 + |e + c * z| ≤ (1 + |e| + |c|) * (1 + |z|) := by
  have h1 : |e + c * z| ≤ |e| + |c| * |z| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
  nlinarith [mul_nonneg (abs_nonneg e) (abs_nonneg z), abs_nonneg z, abs_nonneg c]

lemma growth_affine {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (h : ∀ x, |f x| ≤ K * (1 + |x|) ^ n)
    (e c z : ℝ) : |f (e + c * z)| ≤ K * (1 + |e| + |c|) ^ n * (1 + |z|) ^ n := by
  refine (h _).trans ?_
  rw [mul_assoc K, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (affine_growth e c z) _) hK

/-- Integration by parts along an affine map. -/
theorem gau_ibp_affine {g1 g2 : ℝ → ℝ} (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (hc2 : Continuous g2)
    {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hb : ∀ x, |g2 x| ≤ K * (1 + |x|) ^ n) (e c a b : ℝ) :
    Integrable (fun z => a * g1 (e + c * z) + b * c * g2 (e + c * z)) gau ∧
    ∫ z, g1 (e + c * z) * (a + b * z) ∂gau =
      ∫ z, (a * g1 (e + c * z) + b * c * g2 (e + c * z)) ∂gau := by
  have hc1 : Continuous g1 := continuous_iff_continuousAt.2 fun x => (hg1 x).continuousAt
  have b1 := growth_of_deriv hg1 hK hb
  have hK1 : 0 ≤ |g1 0| + K := by positivity
  have c1 : Continuous fun z => g1 (e + c * z) := by fun_prop
  have c2 : Continuous fun z => g2 (e + c * z) := by fun_prop
  have i1 : Integrable (fun z => g1 (e + c * z)) gau :=
    integrable_growth c1 fun z => growth_affine hK1 b1 e c z
  have i2 : Integrable (fun z => g2 (e + c * z)) gau :=
    integrable_growth c2 fun z => growth_affine hK hb e c z
  have i3 : Integrable (fun z => z * g1 (e + c * z)) gau := by
    refine integrable_growth (by fun_prop) (K := (|g1 0| + K) * (1 + |e| + |c|) ^ (n + 1))
      (n := n + 1 + 1) fun z => ?_
    rw [abs_mul, mul_comm, pow_succ (1 + |z|) (n + 1), ← mul_assoc]
    exact mul_le_mul (growth_affine hK1 b1 e c z) (by linarith) (abs_nonneg _) (by positivity)
  have ibp : ∫ z, z * g1 (e + c * z) ∂gau = ∫ z, c * g2 (e + c * z) ∂gau := by
    refine gau_ibp (h := fun z => g1 (e + c * z)) (fun z => ?_) (by fun_prop)
      (K := |c| * (K * (1 + |e| + |c|) ^ n)) (by positivity) (n := n) fun z => ?_
    · have h1 : HasDerivAt (fun z => e + c * z) c z := by
        simpa using ((hasDerivAt_id z).const_mul c).const_add e
      have := (hg1 (e + c * z)).comp z h1
      rw [mul_comm]; exact this
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (growth_affine hK hb e c z) (abs_nonneg _)
  refine ⟨(i1.const_mul _).add (i2.const_mul _), ?_⟩
  have e1 : ∀ z, g1 (e + c * z) * (a + b * z) = a * g1 (e + c * z) + b * (z * g1 (e + c * z)) :=
    fun z => by ring
  have e2 : ∀ z, a * g1 (e + c * z) + b * c * g2 (e + c * z) =
      a * g1 (e + c * z) + b * (c * g2 (e + c * z)) := fun z => by ring
  simp only [e1, e2]
  rw [integral_add (i1.const_mul _) (i3.const_mul _),
    integral_add (i1.const_mul _) ((i2.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, ibp]

end LastTools

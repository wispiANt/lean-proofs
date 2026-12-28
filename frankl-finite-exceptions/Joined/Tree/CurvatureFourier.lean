module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace

namespace WindowTree

variable {Ω : Type*}

noncomputable def phase (t x : ℝ) : ℂ :=
  Complex.exp (↑(2*Real.pi*t*x) * Complex.I)

theorem phase_add (t x y : ℝ) : phase t (x+y) = phase t x * phase t y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring

theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp

/-- Use a product-test estimate on two finite laws to compare tests of
the sum. The coefficient is the L¹ norm of the Fourier transform.
This is the disjoint versus one-overlap comparison in §24.6(b)
before the one-label score correction. -/
theorem curvature_fourier_sum_transfer (S : Finset Ω) (w : Ω → ℂ)
    (X Y : Ω → ℝ) (h : ℝ → ℂ) (ε : ℝ)
    (hcont : Continuous h) (hint : Integrable h) (hFourier : Integrable (𝓕 h))
    (hprod : ∀ f g : ℝ → ℂ, (∀ z, ‖f z‖ ≤ 1) → (∀ z, ‖g z‖ ≤ 1) →
      ‖∑ x ∈ S, w x*f (X x)*g (Y x)‖ ≤ ε) :
    ‖∑ x ∈ S, w x*h (X x+Y x)‖ ≤ ε*(∫ t, ‖𝓕 h t‖) := by
  have hinv (z : ℝ) : h z = ∫ t, phase t z * 𝓕 h t := by
    rw [← congrFun (hcont.fourierInv_fourier_eq hint hFourier) z, Real.fourierInv_eq']
    simp only [phase, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 1
    funext x
    congr 2
    ring
  have hterm (z : ℝ) : Integrable (fun t => phase t z * 𝓕 h t) := by
    apply Integrable.mono' hFourier.norm
    · exact (show Continuous (fun t => phase t z) by unfold phase; fun_prop).aestronglyMeasurable.mul
        hFourier.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, phase_norm, one_mul]
  have hsum : (∑ x ∈ S, w x*h (X x+Y x)) =
      ∫ t, (∑ x ∈ S, w x*phase t (X x)*phase t (Y x)) * 𝓕 h t := by
    simp only [hinv]
    conv_lhs =>
      enter [2,x]
      rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun x _ => (hterm (X x+Y x)).const_mul _)]
    apply integral_congr_ae
    filter_upwards with t
    rw [sum_mul]
    exact sum_congr rfl (fun x _ => by rw [phase_add]; ring)
  rw [hsum, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hFourier.norm.const_mul ε)
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (hprod (phase t) (phase t) (fun z => le_of_eq (phase_norm t z))
      (fun z => le_of_eq (phase_norm t z))) (norm_nonneg _)


/-- A compactly supported twice continuously differentiable weight has
an integrable Fourier transform, with a uniform quadratic majorant. -/
theorem curvature_compact_fourier (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) :
    Integrable (𝓕 f) := by
  have hs' (k : ℕ) : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hi (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport (hs' k)
  let C := (∫ v, ‖f v‖) + (4*Real.pi^2)⁻¹ * (∫ v, ‖iteratedDeriv 2 f v‖)
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfI
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul C) hc.aestronglyMeasurable
  filter_upwards with u
  change ‖𝓕 f u‖ ≤ C*(1+u^2)⁻¹
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr
    (by simpa only [mul_comm ‖𝓕 f u‖] using Real.one_add_sq_mul_norm_fourier_le hf hi u)

/-- Real product tests suffice for the complex Fourier integrand.
Separate the two real and two imaginary products. -/
theorem curvature_fourier_real_products (S : Finset Ω) (w X Y : Ω → ℝ)
    (h : ℝ → ℂ) (ε : ℝ) (hcont : ContDiff ℝ 2 h) (hs : HasCompactSupport h)
    (hprod : ∀ f g : ℝ → ℝ, (∀ z, |f z| ≤ 1) → (∀ z, |g z| ≤ 1) →
      |∑ x ∈ S, w x*f (X x)*g (Y x)| ≤ ε) :
    ‖∑ x ∈ S, (w x : ℂ)*h (X x+Y x)‖ ≤ (4*ε)*(∫ t, ‖𝓕 h t‖) := by
  apply curvature_fourier_sum_transfer S (fun x => w x) X Y h (4*ε) hcont.continuous
    (hcont.continuous.integrable_of_hasCompactSupport hs) (curvature_compact_fourier h hcont hs)
  intro f g hf hg
  let fr z := (f z).re
  let fi z := (f z).im
  let gr z := (g z).re
  let gi z := (g z).im
  have hfr z := (Complex.abs_re_le_norm (f z)).trans (hf z)
  have hfi z := (Complex.abs_im_le_norm (f z)).trans (hf z)
  have hgr z := (Complex.abs_re_le_norm (g z)).trans (hg z)
  have hgi z := (Complex.abs_im_le_norm (g z)).trans (hg z)
  let q := ∑ x ∈ S, (w x : ℂ)*f (X x)*g (Y x)
  have hreal : q.re = (∑ x ∈ S, w x * fr (X x) * gr (Y x)) -
      (∑ x ∈ S, w x * fi (X x) * gi (Y x)) := by
    dsimp [q,fr,fi,gr,gi]
    change Complex.reCLM (∑ x ∈ S, (w x : ℂ)*f (X x)*g (Y x)) = _
    rw [map_sum]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, ← sum_sub_distrib]
  have him : q.im = (∑ x ∈ S, w x * fr (X x) * gi (Y x)) +
      (∑ x ∈ S, w x * fi (X x) * gr (Y x)) := by
    dsimp [q,fr,fi,gr,gi]
    change Complex.imCLM (∑ x ∈ S, (w x : ℂ)*f (X x)*g (Y x)) = _
    rw [map_sum]
    simp only [Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, ← sum_add_distrib]
  apply (Complex.norm_le_abs_re_add_abs_im q).trans
  rw [hreal, him]
  exact (add_le_add ((abs_sub _ _).trans (add_le_add (hprod fr gr hfr hgr) (hprod fi gi hfi hgi)))
    ((abs_add_le _ _).trans (add_le_add (hprod fr gi hfr hgi) (hprod fi gr hfi hgr)))).trans_eq (by ring)

end WindowTree

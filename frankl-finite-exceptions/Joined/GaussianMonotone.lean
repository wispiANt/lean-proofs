module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Joined.Components

@[expose] public section

/-! Monotonicity of the Gaussian first moment for a section (§6.2, Step 2). -/

open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Pointwise

noncomputable section

namespace Diffuse

/-- The Gaussian first moment has nonnegative component in every direction
in which the section is closed under nonnegative translations. -/
theorem gaussian_moment_inner_nonneg {N : ℕ} (E : Set (Vec N)) (hE : MeasurableSet E)
    (v : Vec N) (hEpos : ∀ x ∈ E, ∀ s : ℝ, 0 ≤ s → x + s • v ∈ E) :
    0 ≤ inner ℝ v (∫ g in E, g ∂stdGaussian (Vec N)) := by
  by_cases hv : v = 0
  · simp [hv]
  let γ := stdGaussian (Vec N)
  let L : StrongDual ℝ (Vec N) := innerSL ℝ v
  let R := (Submodule.span ℝ ({v} : Set (Vec N)))ᗮ.reflection
  have hv₂ : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  let s (g : Vec N) := 2 * inner ℝ v g / ‖v‖ ^ 2
  have hR (g : Vec N) : R g = g - s g • v := by
    unfold R
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      neg_sub, two_smul, ← add_smul]
    congr 2
    dsimp [s]
    ring
  have hRscore (g : Vec N) : inner ℝ v (R g) = -inner ℝ v g := by
    rw [hR, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [s]
    field_simp
    ring
  have hRin (g : Vec N) (hg : g ∈ E) (hscore : inner ℝ v g ≤ 0) : R g ∈ E := by
    rw [hR, sub_eq_add_neg, ← neg_smul]
    exact hEpos g hg (-s g) (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hv₂.le))
  have hRflip (g : Vec N) (hg : R g ∈ E) (hscore : 0 ≤ inner ℝ v g) : g ∈ E := by
    have h := hEpos (R g) hg (s g) (div_nonneg (by linarith) hv₂.le)
    rwa [hR, sub_add_cancel] at h
  let f (g : Vec N) := E.indicator L g
  have hf : Integrable f γ := (IsGaussian.integrable_dual γ L).indicator hE
  have hmap : MeasurePreserving R γ γ := ⟨R.continuous.measurable, stdGaussian_map R⟩
  have hg : (∫ g, f (R g) ∂γ) = ∫ g, f g ∂γ :=
    hmap.integral_comp R.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding f
  have hsum : ∀ g, 0 ≤ f g + f (R g) := by
    intro g
    have hLcoef : L (R g) = -L g := hRscore g
    by_cases hg : g ∈ E <;> by_cases hrg : R g ∈ E
    · simp [f, hg, hrg, hLcoef]
    · have hp : 0 ≤ L g := (lt_of_not_ge fun hp => hrg (hRin g hg hp)).le
      simp [f, hg, hrg, hp]
    · have hn : L g ≤ 0 := (lt_of_not_ge fun hn => hg (hRflip g hrg hn)).le
      simp [f, hg, hrg, hLcoef, hn]
    · simp [f, hg, hrg]
  have hn : 0 ≤ ∫ g, f g ∂γ := by
    have h := integral_nonneg (f := fun g => f g + f (R g)) hsum (μ := γ)
    have hfR : Integrable (fun x => f (R x)) γ := hmap.integrable_comp_of_integrable hf
    rw [integral_add hf hfR, hg] at h
    linarith
  change 0 ≤ L (∫ g in E, g ∂γ)
  have hi : IntegrableOn (fun x : Vec N => x) E γ := (IsGaussian.integrable_id (μ := γ)).integrableOn
  rw [← L.integral_comp_comm hi, ← integral_indicator hE]
  exact hn

/-- The first moment of a section is increasing when the section is closed
under translations from each earlier coordinate to each later coordinate. -/
theorem gaussian_moment_monotone {N : ℕ} (E : Set (Vec N)) (hE : MeasurableSet E)
    (h : ∀ (i j : Fin N), i < j → ∀ g ∈ E, ∀ s : ℝ, 0 ≤ s →
      g + s • (EuclideanSpace.single j 1 - EuclideanSpace.single i 1) ∈ E) :
    Monotone (fun i : Fin N => (∫ g in E, g ∂stdGaussian (Vec N)) i) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have hh := gaussian_moment_inner_nonneg E hE _ (h i j hij)
  rw [inner_sub_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at hh
  exact sub_nonneg.mp (by simpa using hh)

/-- The enlarged sections in §6.1 are closed because their enlargement
uses a compact translation ball. -/
theorem enlargedSection_isClosed {N : ℕ} (E B : Set (Vec N)) (v : Vec N)
    (hE : IsClosed E) (hB : IsCompact B) : IsClosed (enlargedSection E v B) := by
  have h : enlargedSection E v B = (fun g => g + v) ⁻¹' (E + B) := by
    ext g
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,hx,y,hy,by abel⟩
    · rintro ⟨x,hx,y,hy,heq⟩
      change x + y = g + v at heq
      exact ⟨x,hx,y,hy,by rw [← add_sub_cancel_right g v, ← heq]; abel_nf⟩
  rw [h]
  exact (hE.add_right_of_isCompact hB).preimage (continuous_id.add continuous_const)

/-- The enlarged section used for the test has an increasing first moment. -/
theorem enlargedSection_gaussian_moment_monotone {N : ℕ}
    (D : Finset (Finset (Fin N))) (a σ : ℝ) (e : ℕ → ℝ) (v : Vec N)
    (B : Set (Vec N)) (hB : IsCompact B) (hσ : 0 ≤ σ) :
    Monotone (fun i : Fin N =>
      (∫ g in enlargedSection (gaussianSection D a σ e) v B, g ∂stdGaussian (Vec N)) i) := by
  apply gaussian_moment_monotone _
    (enlargedSection_isClosed _ B v (gaussianSection_isClosed D a σ e) hB).measurableSet
  intro i j hij g hg r hr
  exact enlargedSection_add D a σ e _ v B hσ
    (fun y _ => by
      rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hr (prefixVec_shift_nonpos hij)) g hg

end Diffuse

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-! The integral Fourier transform agrees almost everywhere with its
L² version and with the L¹ inverse when that inverse is integrable. -/

open Set MeasureTheory FourierTransform
open scoped Topology ENNReal RealInnerProductSpace SchwartzMap
noncomputable section

namespace Diffuse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem price_fourier_integral_pair (f g : E → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, g ξ * 𝓕 f ξ) = ∫ x, 𝓕 g x * f x := by
  have hL : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm _ _
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar (continuous_inner : Continuous (fun p : E × E => ⟪p.1,p.2⟫)) hf hg
  rw [hL] at h
  change (∫ ξ, 𝓕 f ξ • g ξ) = ∫ x, f x • 𝓕 g x at h
  simpa only [smul_eq_mul,mul_comm] using h

private theorem price_fourier_inv_integral_pair (f g : E → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, g ξ * 𝓕⁻ f ξ) = ∫ x, 𝓕⁻ g x * f x := by
  have hL : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm _ _)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E)
    Real.continuous_fourierChar (continuous_inner.neg : Continuous (fun p : E × E => -⟪p.1,p.2⟫)) hf hg
  rw [hL] at h
  change (∫ ξ, 𝓕⁻ f ξ • g ξ) = ∫ x, f x • 𝓕⁻ g x at h
  simpa only [smul_eq_mul,mul_comm] using h

theorem price_fourier_continuous (f : E → ℂ) (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem price_fourierInv_continuous (f : E → ℂ) (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  have h : 𝓕⁻ f = (𝓕 f) ∘ Neg.neg := funext (Real.fourierInv_eq_fourier_neg f)
  rw [h]
  exact (price_fourier_continuous f hf).comp continuous_neg

theorem price_fourier_ae_eq_L2 (f : E → ℂ) (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) :
    (𝓕 (h₂.toLp f) : Lp (α := E) ℂ 2 volume) =ᵐ[volume] 𝓕 f := by
  let F := h₂.toLp f
  let G : Lp (α := E) ℂ 2 volume := 𝓕 F
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp G).locallyIntegrable (by norm_num))
    (price_fourier_continuous f h₁).locallyIntegrable ?_
  intro g hg hC
  let g' := (Complex.ofRealCLM ∘ g)
  have hC' : HasCompactSupport g' := hC.comp_left rfl
  have hg' : ContDiff ℝ (⊤ : ℕ∞) g' := Complex.ofRealCLM.contDiff.comp hg
  let φ := hC'.toSchwartzMap hg'
  have hφ (x : E) : φ x = (g x : ℂ) := rfl
  have h := congrArg (fun D : 𝓢'(E,ℂ) => D φ) (Lp.fourier_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at h
  have hF : (∫ x, 𝓕 φ x • F x) = ∫ x, 𝓕 (φ : E → ℂ) x * f x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [SchwartzMap.fourier_coe,show F x = f x from hx,smul_eq_mul]
  rw [hF,← price_fourier_integral_pair f φ h₁ φ.integrable] at h
  simpa only [hφ,Complex.real_smul,smul_eq_mul,G] using h.symm

theorem price_fourier_L2_norm (f : E → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    ∃ h : MemLp (𝓕 f) 2 volume, ‖h.toLp (𝓕 f)‖ = ‖h₂.toLp f‖ := by
  let F := h₂.toLp f
  let G : Lp (α := E) ℂ 2 volume := 𝓕 F
  have he := price_fourier_ae_eq_L2 f h₁ h₂
  have hg : MemLp (𝓕 f) 2 volume := (Lp.memLp G).ae_eq he
  have hEq : hg.toLp (𝓕 f) = G := by
    apply Lp.ext
    exact hg.coeFn_toLp.trans he.symm
  exact ⟨hg,hEq ▸ Lp.norm_fourier_eq F⟩

set_option maxHeartbeats 850000 in
theorem price_fourierInv_ae_eq (f : E → ℂ) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) : 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  refine ae_eq_of_integral_contDiff_smul_eq (price_fourierInv_continuous _ hF).locallyIntegrable
    hf.locallyIntegrable ?_
  intro g hg hG
  let g' := Complex.ofRealCLM ∘ g
  have hg' : ContDiff ℝ (⊤ : ℕ∞) g' := Complex.ofRealCLM.contDiff.comp hg
  have hG' : HasCompactSupport g' := hG.comp_left rfl
  let φ := hG'.toSchwartzMap hg'
  have hφ (x : E) : φ x = (g x : ℂ) := rfl
  let χ : E → ℂ := 𝓕 f
  let φInv : 𝓢(E,ℂ) := 𝓕⁻ φ
  have hP : 𝓕⁻ (φ : E → ℂ) = (φInv : E → ℂ) := (SchwartzMap.fourierInv_coe φ).symm
  have hQ : 𝓕 (φInv : E → ℂ) = (φ : E → ℂ) := by
    rw [← SchwartzMap.fourier_coe,show φInv = 𝓕⁻ φ from rfl,fourier_fourierInv_eq]
  have h := price_fourier_inv_integral_pair χ (φ : E → ℂ) hF φ.integrable
  rw [hP] at h
  have h' := price_fourier_integral_pair f (φInv : E → ℂ) hf φInv.integrable
  rw [hQ] at h'
  have he := h.trans h'
  change (∫ x, φ x * 𝓕⁻ (𝓕 f) x) = ∫ x, φ x * f x at he
  simpa only [hφ,← Complex.real_smul] using he

end Diffuse

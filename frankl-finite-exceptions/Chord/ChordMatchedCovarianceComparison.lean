module

public import Chord.ChordCurvatureComparisonAlgebra
public import Chord.ChordCurvatureMomentComparison

@[expose] public section

/-! Comparison of the two centered moments when the positive
matched endpoint is concave and the density ratio is convex
as a function of the total endpoint distance. -/

open Set MeasureTheory

namespace Chord

def CovarianceMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u f : Ω → ℝ) : Prop :=
  Integrable f μ ∧ Integrable (fun x => u x*f x) μ ∧
    Integrable (fun x => (u x)^2*f x) μ

theorem realCovariance_add_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {u f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (huf : Integrable (fun x => u x*f x) μ) (hug : Integrable (fun x => u x*g x) μ) :
    realCovariance μ u (fun x => f x+g x) = realCovariance μ u f+realCovariance μ u g := by
  unfold realCovariance
  simp_rw [mul_add]
  rw [integral_add huf hug,integral_add hf hg]
  ring

theorem realCovariance_neg_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u f : Ω → ℝ) :
    realCovariance μ u (fun x => -f x) = -realCovariance μ u f := by
  unfold realCovariance
  simp_rw [mul_neg,integral_neg]
  ring

theorem matched_covariance_comparison {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → ℝ} {N P R : ℝ → ℝ} {lo hi V : ℝ}
    {I J : Set ℝ} (hu : ∀ᵐ x ∂μ, u x ∈ Ioo lo hi)
    (hN : StrictMonoOn N (Ioo lo hi)) (hNI : MapsTo N (Ioo lo hi) I)
    (hP : ConcaveOn ℝ I P)
    (hS : StrictMonoOn (fun z => N z+P (N z)) (Ioo lo hi))
    (hSJ : MapsTo (fun z => N z+P (N z)) (Ioo lo hi) J)
    (hR : ConvexOn ℝ J R)
    (huI : Integrable u μ) (huSq : Integrable (fun x => (u x)^2) μ)
    (hMomN : CovarianceMoments μ u (fun x => N (u x)))
    (hMomP : CovarianceMoments μ u (fun x => P (N (u x))))
    (hMomR : CovarianceMoments μ u (fun x => R (N (u x)+P (N (u x)))))
    (hV : 0 ≤ V)
    (hCovN : 0 < realCovariance μ u (fun x => N (u x)))
    (hCovS : 0 < realCovariance μ u (fun x => N (u x)+P (N (u x))))
    (hCovR : realCovariance μ u (fun x => R (N (u x)+P (N (u x)))) ≤ 0) :
    let N₀ (x : Ω) := N (u x)
    let R₀ (x : Ω) := R (N (u x)+P (N (u x)))
    (V*realCovariance μ (fun x => (u x)^2) N₀ / realCovariance μ u N₀) *
        realCovariance μ u R₀ ≤ V*realCovariance μ (fun x => (u x)^2) R₀ := by
  intro N₀ R₀
  let u₂ (x : Ω) := (u x)^2
  let P₀ (x : Ω) := P (N (u x))
  let S₀ (x : Ω) := N₀ x+P₀ x
  obtain ⟨hN₀,hN₁,hN₂⟩ := hMomN
  obtain ⟨hP₀,hP₁,hP₂⟩ := hMomP
  obtain ⟨hR₀,hR₁,hR₂⟩ := hMomR
  have hS₁ : Integrable (fun x => u x*S₀ x) μ :=
    (hN₁.add hP₁).congr (Filter.Eventually.of_forall fun x => by
      change u x*N₀ x+u x*P₀ x = u x*(N₀ x+P₀ x)
      rw [mul_add])
  have hS₂ : Integrable (fun x => u₂ x*S₀ x) μ :=
    (hN₂.add hP₂).congr (Filter.Eventually.of_forall fun x => by
      change u₂ x*N₀ x+u₂ x*P₀ x = u₂ x*(N₀ x+P₀ x)
      rw [mul_add])
  have h₁ := quadratic_covariance_comparison hu hS hSJ hR huI huSq (hN₀.add hP₀)
    hS₁ hS₂ hR₀ hR₁ hR₂ hCovS.ne'
  have hn₁ : Integrable (fun x => u x*(-P₀ x)) μ :=
    hP₁.neg.congr (Filter.Eventually.of_forall fun x => (mul_neg (u x) (P₀ x)).symm)
  have hn₂ : Integrable (fun x => u₂ x*(-P₀ x)) μ :=
    hP₂.neg.congr (Filter.Eventually.of_forall fun x => (mul_neg (u₂ x) (P₀ x)).symm)
  have h₂ := quadratic_covariance_comparison hu hN hNI hP.neg huI huSq hN₀ hN₁ hN₂
    hP₀.neg hn₁ hn₂ hCovN.ne'
  change (realCovariance μ u₂ N₀/realCovariance μ u N₀)*realCovariance μ u (fun x => -P₀ x) ≤
    realCovariance μ u₂ (fun x => -P₀ x) at h₂
  rw [realCovariance_neg_right,realCovariance_neg_right] at h₂
  have he₁ : realCovariance μ u S₀ = realCovariance μ u N₀+realCovariance μ u P₀ :=
    realCovariance_add_right μ hN₀ hP₀ hN₁ hP₁
  have he₂ : realCovariance μ u₂ S₀ = realCovariance μ u₂ N₀+realCovariance μ u₂ P₀ :=
    realCovariance_add_right μ hN₀ hP₀ hN₂ hP₂
  have hN_S : (realCovariance μ u₂ N₀/realCovariance μ u N₀)*realCovariance μ u S₀ ≥
      realCovariance μ u₂ S₀ := by
    rw [he₁,he₂,mul_add,div_mul_cancel₀ _ hCovN.ne']
    linarith only [h₂]
  exact chord_second_signed_moment_ge hV hCovS hCovR hN_S h₁

end Chord

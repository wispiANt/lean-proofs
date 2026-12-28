module

public import Chord.ConvexCovariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! A nonzero quadratic weight orthogonal to constants and to a
strictly increasing function has two crossings in its support interval. -/

open MeasureTheory Set Filter

namespace Chord

private theorem zero_of_single_increasing_crossing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u W : Ω → ℝ} {Z : ℝ → ℝ} {lo hi c : ℝ}
    (hc : c ∈ Ioo lo hi) (hZ : StrictMonoOn Z (Ioo lo hi))
    (hu : ∀ᵐ x ∂μ, u x ∈ Ioo lo hi)
    (hW : Integrable W μ) (hWZ : Integrable (fun x => W x*Z (u x)) μ)
    (h₀ : ∫ x, W x ∂μ = 0) (h₁ : ∫ x, W x*Z (u x) ∂μ = 0)
    (hs : ∀ᵐ x ∂μ, (u x < c → W x ≤ 0) ∧ (c < u x → 0 ≤ W x) ∧ (u x = c → W x = 0)) :
    ∀ᵐ x ∂μ, W x = 0 := by
  let f (x : Ω) := W x*(Z (u x)-Z c)
  have he (x : Ω) : f x = W x*Z (u x)-Z c*W x := by unfold f; ring
  have hf : Integrable f μ := (hWZ.sub (hW.const_mul (Z c))).congr (ae_of_all _ (fun x => (he x).symm))
  have hI : ∫ x, f x ∂μ = 0 := by
    simp_rw [he]
    rw [integral_sub hWZ (hW.const_mul (Z c)),integral_const_mul,h₀,h₁,mul_zero,sub_zero]
  have hnon : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hu,hs] with x hx hsx
    rcases lt_trichotomy (u x) c with hl | heq | hr
    · exact mul_nonneg_of_nonpos_of_nonpos (hsx.1 hl) (sub_nonpos.mpr (hZ hx hc hl).le)
    · simp [f,heq]
    · exact mul_nonneg (hsx.2.1 hr) (sub_nonneg.mpr (hZ hc hx hr).le)
  have hf₀ := (integral_eq_zero_iff_of_nonneg_ae hnon hf).mp hI
  filter_upwards [hu,hs,hf₀] with x hx hsx hh
  rcases lt_trichotomy (u x) c with hlt | heq | hgt
  · exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (hZ hx hc hlt).ne)
  · exact hsx.2.2 heq
  · exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (hZ hc hx hgt).ne')

theorem quadratic_covariance_roots {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Ω → ℝ} {Z : ℝ → ℝ} {lo hi a b : ℝ}
    (hu : ∀ᵐ x ∂μ, u x ∈ Ioo lo hi) (hZ : StrictMonoOn Z (Ioo lo hi)) :
    let W (x : Ω) := (u x)^2-a*u x-b
    Integrable W μ → Integrable (fun x => W x*Z (u x)) μ →
    (∫ x, W x ∂μ) = 0 → (∫ x, W x*Z (u x) ∂μ) = 0 →
    (¬ ∀ᵐ x ∂μ, W x = 0) →
    ∃ l r, l ∈ Ioo lo hi ∧ r ∈ Ioo lo hi ∧ l < r ∧ ∀ x, W x = (u x-l)*(u x-r) := by
  intro W hW hWZ h₀ h₁ hne
  have hneg : ∃ x, u x ∈ Ioo lo hi ∧ W x < 0 := by
    by_contra! hn
    exact hne ((integral_eq_zero_iff_of_nonneg_ae
      (hu.mono fun x hx => hn x hx) hW).mp h₀)
  have hpos : ∃ x, u x ∈ Ioo lo hi ∧ 0 < W x := by
    by_contra! hn
    have hI : ∫ x, -W x ∂μ = 0 := by rw [integral_neg,h₀,neg_zero]
    exact hne (((integral_eq_zero_iff_of_nonneg_ae
      (hu.mono fun x hx => neg_nonneg.mpr (hn x hx)) hW.neg).mp hI).mono
        fun x hx => neg_eq_zero.mp hx)
  obtain ⟨z,hz,hNz⟩ := hneg
  let D := (a/2)^2+b
  have hD : 0 < D := by
    unfold D
    dsimp [W] at hNz
    nlinarith only [hNz,sq_nonneg (u z-a/2)]
  let l := a/2-Real.sqrt D
  let r := a/2+Real.sqrt D
  have hsqrt := Real.sq_sqrt hD.le
  have hlr : l < r := by
    have h := Real.sqrt_pos.mpr hD
    dsimp [l,r]
    linarith only [h]
  have hfac (x : Ω) : W x = (u x-l)*(u x-r) := by
    dsimp [W,l,r,D] at hsqrt ⊢
    nlinarith only [hsqrt]
  have hz' : u z ∈ Ioo l r := by
    rw [hfac] at hNz
    rcases (mul_neg_iff.mp hNz) with h | h
    · exact ⟨sub_pos.mp h.1,sub_neg.mp h.2⟩
    · exact False.elim ((sub_pos.mp h.2).not_ge ((sub_neg.mp h.1).le.trans hlr.le))
  have hlHi := hz'.1.trans hz.2
  have hrLo := hz.1.trans hz'.2
  have hlLo : lo < l := by
    by_contra! hl
    obtain ⟨x,hx,hWx⟩ := hpos
    have hpx : r < u x := by
      rw [hfac] at hWx
      exact sub_pos.mp (pos_of_mul_pos_right hWx (sub_nonneg.mpr (hl.trans hx.1.le)))
    have hr : r ∈ Ioo lo hi := ⟨hrLo,hpx.trans hx.2⟩
    apply hne
    apply zero_of_single_increasing_crossing hr hZ hu hW hWZ h₀ h₁
    filter_upwards [hu] with y hy
    rw [hfac]
    have hh : 0 ≤ u y-l := sub_nonneg.mpr (hl.trans hy.1.le)
    exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr h.le),
      fun h => mul_nonneg hh (sub_nonneg.mpr h.le), by intro he; simp [he]⟩
  have hrHi : r < hi := by
    by_contra! hr
    let N (x : Ω) := -W x
    have hN : ∀ᵐ x ∂μ, N x = 0 := by
      apply zero_of_single_increasing_crossing (W := N) (c := l) ⟨hlLo,hlHi⟩ hZ hu (show Integrable N μ from hW.neg)
      · change Integrable (fun x => -W x*Z (u x)) μ
        simpa only [neg_mul] using (show Integrable (fun x => -(W x*Z (u x))) μ from hWZ.neg)
      · change (∫ x, -W x ∂μ) = 0
        rw [integral_neg,h₀,neg_zero]
      · change (∫ x, -W x*Z (u x) ∂μ) = 0
        simp_rw [neg_mul]
        rw [integral_neg,h₁,neg_zero]
      · filter_upwards [hu] with y hy
        rw [show N y = -(W y) by rfl,hfac,← mul_neg]
        have hh : 0 ≤ -(u y-r) := neg_nonneg.mpr (sub_nonpos.mpr (hy.2.le.trans hr))
        exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hh,
          fun h => mul_nonneg (sub_nonneg.mpr h.le) hh, by intro he; simp [he]⟩
    exact hne (hN.mono fun _ he => neg_eq_zero.mp he)
  exact ⟨l,r,⟨hlLo,hlHi⟩,⟨hrLo,hrHi⟩,hlr,hfac⟩

end Chord

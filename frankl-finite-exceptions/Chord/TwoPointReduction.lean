module

public import Chord.Perturbation

@[expose] public section

/-! Pass a cutoff bound from two-point laws to an arbitrary law
of the same interior mean, retaining the unit-Bernoulli equality case. -/

open MeasureTheory Set

namespace Chord

theorem integral_bound_of_two_point_tests (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) (hf : Integrable f μ)
    {m p : ℝ} (hm : (∫ z, z ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hdirac : f m < p)
    (htest : ∀ l u, 0 ≤ l → l < m → m < u → u ≤ 1 →
      (u-m)*f l+(m-l)*f u ≤ (u-l)*p)
    (hstrict : ∀ l u, 0 ≤ l → l < m → m < u → u ≤ 1 →
      (l ≠ 0 ∨ u ≠ 1) → (u-m)*f l+(m-l)*f u < (u-l)*p) :
    (∫ z, f z ∂μ) ≤ p ∧
      ((∫ z, f z ∂μ) = p → ∀ᵐ z ∂μ, z ∈ ({0,1} : Set ℝ)) := by
  obtain ⟨L, hline⟩ := supporting_line_of_two_point_tests f hm₀ hm₁ hdirac.le htest
  have hi : Integrable (fun z : ℝ => z) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ hz => hz.1) (hμ.mono fun _ hz => hz.2)
  have hI : Integrable (fun z : ℝ => z-m) μ := hi.sub (integrable_const m)
  have hA : Integrable (fun z => p-L*(z-m)) μ := (integrable_const p).sub (hI.const_mul L)
  have hmean : (∫ z, p-L*(z-m) ∂μ) = p := by
    rw [integral_sub (integrable_const p) (hI.const_mul L), integral_const_mul,
      integral_sub hi (integrable_const m), integral_const, integral_const]
    simp [hm, probReal_univ]
  refine ⟨(integral_mono_ae hf hA (hμ.mono hline)).trans_eq hmean, fun he => ?_⟩
  have hcontact := supporting_line_ae_contact μ f hf hμ hm he hline
  have hne : ∀ᵐ z ∂μ, z ≠ m := by
    filter_upwards [hcontact] with z hz he'
    rw [he', sub_self, mul_zero, sub_zero] at hz
    exact hdirac.ne hz
  have hnon : ¬ ∀ᵐ z ∂μ, z = m := by
    intro h
    obtain ⟨z,hz,hnz⟩ := (h.and hne).exists
    exact hnz hz
  let C := {z | z ∈ Icc (0 : ℝ) 1 ∧ f z = p-L*(z-m)}
  obtain ⟨⟨l, hl, hlm⟩, ⟨u, hu, hmu⟩⟩ :=
    contact_points_across_mean μ (C := C) (hμ.and hcontact) hi hm hnon
  have hends (a b : ℝ) (ha : a ∈ C) (hb : b ∈ C) (ham : a < m) (hmb : m < b) :
      a = 0 ∧ b = 1 := by
    by_contra! hh
    have hEither : a ≠ 0 ∨ b ≠ 1 := by
      by_cases ha₀ : a = 0
      · exact Or.inr (hh ha₀)
      · exact Or.inl ha₀
    have h := hstrict a b ha.1.1 ham hmb hb.1.2 hEither
    rw [ha.2, hb.2, show (b-m)*(p-L*(a-m))+(m-a)*(p-L*(b-m)) = (b-a)*p by ring] at h
    exact (lt_irrefl _ h)
  filter_upwards [hμ.and hcontact, hne] with z hz hz'
  rcases lt_or_gt_of_ne hz' with hz₀ | hz₁
  · simp only [mem_insert_iff, mem_singleton_iff]
    exact Or.inl (hends z u hz hu hz₀ hmu).1
  · simp only [mem_insert_iff, mem_singleton_iff]
    exact Or.inr (hends l z hl hz hlm hz₁).2

end Chord

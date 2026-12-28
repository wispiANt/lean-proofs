module

public import Chord.AnalyticKernel

@[expose] public section

open MeasureTheory

namespace Chord

theorem variance_deficit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (hr : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : (∫ ω, Y ω ∂P) = m) :
    let v := ∫ ω, (Y ω - m)^2 ∂P
    v ≤ m*(1-m) ∧ (v = m*(1-m) ↔ ∀ᵐ ω ∂P, Y ω ∈ ({0,1} : Set ℝ)) := by
  let v := ∫ ω, (Y ω - m)^2 ∂P
  let f ω := Y ω * (1 - Y ω)
  have hi : Integrable Y P :=
    (integrable_const (1 : ℝ)).mono_nonneg hY.aestronglyMeasurable
      (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2)
  have hq : Integrable (fun ω => Y ω ^ 2) P := by
    apply (integrable_const (1 : ℝ)).mono_nonneg (hY.pow_const 2).aestronglyMeasurable
    · exact ae_of_all _ fun _ => sq_nonneg _
    · exact hr.mono fun _ h => by simpa using pow_le_pow_left₀ h.1 h.2 2
  have hfdef : f = (fun ω => Y ω - Y ω^2) := by
    funext ω
    unfold f
    ring
  have hf : Integrable f P := by
    rw [hfdef]
    exact hi.sub hq
  have hf₀ : 0 ≤ᵐ[P] f := hr.mono fun _ h => mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have hv : v = (∫ ω, Y ω ^ 2 ∂P) - m^2 := by
    have he : (fun ω => (Y ω - m)^2) = fun ω => Y ω^2 - (2*m)*Y ω + m^2 := by
      funext ω
      ring
    dsimp only [v]
    have hI : Integrable (fun ω => Y ω^2 - (2*m)*Y ω) P := hq.sub (hi.const_mul _)
    rw [he, integral_add hI (integrable_const _),
      integral_sub hq (hi.const_mul _), integral_const_mul, hm, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    ring
  have hgap : m*(1-m) - v = ∫ ω, f ω ∂P := by
    rw [hv, hfdef, integral_sub hi hq, hm]
    ring
  refine ⟨sub_nonneg.mp ?_, ?_⟩
  · rw [hgap]
    exact integral_nonneg_of_ae hf₀
  change v = m*(1-m) ↔ _
  constructor
  · intro he
    have hzero : ∫ ω, f ω ∂P = 0 := by rwa [he, sub_self, eq_comm] at hgap
    have hea := (integral_eq_zero_iff_of_nonneg_ae hf₀ hf).mp hzero
    filter_upwards [hea] with ω hω
    change Y ω * (1 - Y ω) = 0 at hω
    rcases mul_eq_zero.mp hω with h | h
    · simp [h]
    · have h' : Y ω = 1 := by linarith only [h]
      simp [h']
  · intro he
    have hz : f =ᵐ[P] (0 : Ω → ℝ) := by
      filter_upwards [he] with ω hω
      rcases hω with h | h
      · change Y ω = 0 at h
        simp [f, h]
      · change Y ω = 1 at h
        simp [f, h]
    rw [integral_congr_ae hz] at hgap
    simp only [Pi.zero_apply, integral_zero] at hgap
    linarith only [hgap]

end Chord

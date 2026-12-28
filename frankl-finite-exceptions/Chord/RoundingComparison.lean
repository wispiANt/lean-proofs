module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory

namespace Chord

private theorem integral_quota_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → ℝ) (hT : Integrable T P)
    (A C : Set Ω) (hA : MeasurableSet A) (hC : MeasurableSet C)
    {b : ℝ} (h₀ : ∀ᵐ ω ∂P, ω ∈ A → T ω ≤ b)
    (h₁ : ∀ᵐ ω ∂P, ω ∉ A → b ≤ T ω) :
    (∫ ω in C, b-T ω ∂P) ≤ ∫ ω in A, b-T ω ∂P := by
  have hI : Integrable (fun ω => b - T ω) P := (integrable_const b).sub hT
  rw [← integral_indicator hC, ← integral_indicator hA]
  apply integral_mono_ae (hI.indicator hC) (hI.indicator hA)
  filter_upwards [h₀, h₁] with ω ha hb
  by_cases h : ω ∈ A <;> by_cases h' : ω ∈ C <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, h', ha, hb]

private theorem shift_quota_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → ℝ) (hT : Integrable T P)
    (B : Set Ω) (x u : ℝ) :
    (∫ ω in B, u-T ω ∂P) = (∫ ω in B, x-T ω ∂P) - (x-u)*P.real B := by
  have he : (fun ω => u - T ω) = fun ω => (x - T ω) - (x-u) := by
    funext ω
    ring
  have hi : Integrable (fun ω => x - T ω) (P.restrict B) :=
    ((integrable_const x).sub hT).integrableOn
  rw [he, integral_sub hi (integrable_const _), setIntegral_const, smul_eq_mul, mul_comm (P.real B)]

theorem rounding_comparison_strict {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S R : Ω → ℝ)
    (hS : Measurable S) (hR : Measurable R) (hSi : Integrable S P)
    {x b V L L₀ : ℝ} (i : ℕ)
    (hSA : (∫ ω in {ω | S ω ≤ b}, x - S ω ∂P) = L * V)
    (hSC : (∫ ω in {ω | R ω ≤ i}, x - S ω ∂P) = L₀ * V)
    (hpos : 0 < P {ω | b < S ω ∧ R ω ≤ i}) :
    (x-b)*(P.real {ω | S ω ≤ b} - P.real {ω | R ω ≤ i}) < (L-L₀)*V := by
  let A := {ω | S ω ≤ b}
  let C := {ω | R ω ≤ i}
  have hA : MeasurableSet A := measurableSet_le hS measurable_const
  have hC : MeasurableSet C := measurableSet_le hR measurable_const
  let φ (ω : Ω) := b - S ω
  have hφ : Integrable φ P := (integrable_const b).sub hSi
  have hmono : C.indicator φ ≤ᵐ[P] A.indicator φ := by
    apply ae_of_all
    intro ω
    by_cases ha : S ω ≤ b <;> by_cases hc : R ω ≤ i <;>
      simp [A, C, φ, ha, hc, sub_nonneg]; linarith
  have hstrict : (∫ ω in C, φ ω ∂P) < ∫ ω in A, φ ω ∂P := by
    rw [← integral_indicator hC, ← integral_indicator hA]
    apply lt_of_le_of_ne (integral_mono_ae (hφ.indicator hC) (hφ.indicator hA) hmono)
    intro he
    have hae := (integral_eq_iff_of_ae_le (hφ.indicator hC) (hφ.indicator hA) hmono).mp he
    have hnull : ∀ᵐ ω ∂P, ω ∉ {ω | b < S ω ∧ R ω ≤ i} := by
      filter_upwards [hae] with ω heq hw
      change b < S ω ∧ R ω ≤ i at hw
      have hnot : ¬S ω ≤ b := not_le.mpr hw.1
      have hz : b-S ω = 0 := by simpa [A, C, φ, hnot, hw.2] using heq
      linarith only [hz, hw.1]
    exact hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr hnull)
  change (∫ ω in C, b-S ω ∂P) < ∫ ω in A, b-S ω ∂P at hstrict
  change (∫ ω in A, x-S ω ∂P) = _ at hSA
  change (∫ ω in C, x-S ω ∂P) = _ at hSC
  rw [shift_quota_moment P S hSi C x b, shift_quota_moment P S hSi A x b, hSC, hSA] at hstrict
  change (x-b)*(P.real A - P.real C) < _
  nlinarith only [hstrict]

theorem rounding_comparisons {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S R : Ω → ℝ)
    (hS : Measurable S) (hR : Measurable R)
    (hSi : Integrable S P) (hRi : Integrable R P)
    {x b j V V₀ L L₀ : ℝ} (i : ℕ) (hj : j = i + 1)
    (hdiscrete : ∀ᵐ ω ∂P, ∃ n : ℕ, R ω = n)
    (hSA : (∫ ω in {ω | S ω ≤ b}, x - S ω ∂P) = L * V)
    (hSC : (∫ ω in {ω | R ω ≤ i}, x - S ω ∂P) = L₀ * V)
    (hRA : (∫ ω in {ω | S ω ≤ b}, x - R ω ∂P) = L * V)
    (hRC : (∫ ω in {ω | R ω ≤ i}, x - R ω ∂P) = L₀ * V₀) :
    let Q := P.real {ω | S ω ≤ b} - P.real {ω | R ω ≤ i}
    (x-b)*Q ≤ (L-L₀)*V ∧ L*V ≤ L₀*V₀+(x-j)*Q := by
  let A := {ω | S ω ≤ b}
  let C := {ω | R ω ≤ i}
  have hA : MeasurableSet A := measurableSet_le hS measurable_const
  have hC : MeasurableSet C := measurableSet_le hR measurable_const
  have h₁ := integral_quota_moment_le P S hSi A C hA hC
    (ae_of_all _ fun _ h => h) (ae_of_all _ fun _ h => le_of_not_ge h)
  have hR₁ : ∀ᵐ ω ∂P, ω ∈ C → R ω ≤ j := by
    apply ae_of_all
    intro ω h
    change R ω ≤ (i : ℝ) at h
    linarith
  have hR₂ : ∀ᵐ ω ∂P, ω ∉ C → j ≤ R ω := by
    filter_upwards [hdiscrete] with ω ⟨n, hn⟩ h
    change ¬R ω ≤ (i : ℝ) at h
    rw [hn, Nat.cast_le] at h
    rw [hj, hn]
    exact_mod_cast (show i + 1 ≤ n by omega)
  have h₂ := integral_quota_moment_le P R hRi C A hC hA hR₁ hR₂
  rw [shift_quota_moment P S hSi C x b, shift_quota_moment P S hSi A x b] at h₁
  rw [shift_quota_moment P R hRi A x j, shift_quota_moment P R hRi C x j] at h₂
  change (∫ ω in A, x-S ω ∂P) = _ at hSA
  change (∫ ω in C, x-S ω ∂P) = _ at hSC
  change (∫ ω in A, x-R ω ∂P) = _ at hRA
  change (∫ ω in C, x-R ω ∂P) = _ at hRC
  rw [hSA, hSC] at h₁
  rw [hRA, hRC] at h₂
  dsimp only
  exact ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩

theorem rounding_variance_bound {x b f j Q V V₀ L L₀ : ℝ} (hL : 0 < L₀) (hf : j-b = 1-f)
    (h₁ : (x-b)*Q ≤ (L-L₀)*V) (h₂ : L*V ≤ L₀*V₀+(x-j)*Q) :
    V ≤ V₀ - (1-f)*Q/L₀ := by
  rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_right hL, add_mul, div_mul_cancel₀ _ hL.ne']
  nlinarith only [h₁, h₂, congrArg (fun t : ℝ => t*Q) hf]

end Chord

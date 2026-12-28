module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory

namespace Chord

theorem supporting_line_of_two_point_tests (φ : ℝ → ℝ) {m p : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hm : φ m ≤ p)
    (tests : ∀ l u, 0 ≤ l → l < m → m < u → u ≤ 1 →
      (u - m) * φ l + (m - l) * φ u ≤ (u - l) * p) :
    ∃ L, ∀ z ∈ Set.Icc (0 : ℝ) 1, φ z ≤ p - L * (z - m) := by
  let up (u : ℝ) := (φ u - p) / (u - m)
  let lo (l : ℝ) := (p - φ l) / (m - l)
  let slopes := up '' Set.Ioc m 1
  have hpair {l u : ℝ} (hl₀ : 0 ≤ l) (hl : l < m) (hu : m < u) (hu₁ : u ≤ 1) :
      up u ≤ lo l := by
    have h := tests l u hl₀ hl hu hu₁
    dsimp [up, lo]
    apply (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hl)).mpr
    nlinarith only [h]
  have hupper (l : ℝ) (hl₀ : 0 ≤ l) (hl : l < m) : lo l ∈ upperBounds slopes := by
    rintro _ ⟨u, hu, rfl⟩
    exact hpair hl₀ hl hu.1 hu.2
  have hbounded : BddAbove slopes := ⟨lo 0, hupper 0 le_rfl hm₀⟩
  have hnonempty : slopes.Nonempty := ⟨up 1, ⟨1, ⟨hm₁, le_rfl⟩, rfl⟩⟩
  refine ⟨-(sSup slopes), fun z hz => ?_⟩
  rcases lt_trichotomy z m with h | h | h
  · have hlo := csSup_le hnonempty (hupper z hz.1 h)
    change sSup slopes ≤ (p - φ z) / (m - z) at hlo
    have he := (le_div_iff₀ (sub_pos.mpr h)).mp hlo
    nlinarith only [he]
  · subst z
    simpa using hm
  · have hup := le_csSup hbounded (show up z ∈ slopes from ⟨z, ⟨h, hz.2⟩, rfl⟩)
    change (φ z - p) / (z - m) ≤ sSup slopes at hup
    have he := (div_le_iff₀ (sub_pos.mpr h)).mp hup
    nlinarith only [he]

theorem supporting_line_ae_contact (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : ℝ → ℝ) {m p L : ℝ} (hi : Integrable φ P)
    (hr : ∀ᵐ z ∂P, z ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∫ z, z ∂P = m) (hφ : ∫ z, φ z ∂P = p)
    (hL : ∀ z ∈ Set.Icc (0 : ℝ) 1, φ z ≤ p - L * (z - m)) :
    ∀ᵐ z ∂P, φ z = p - L * (z - m) := by
  have hz : Integrable (fun z : ℝ => z) P :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2)
  have hzm : Integrable (fun z : ℝ => z - m) P := hz.sub (integrable_const m)
  have hh : Integrable (fun z : ℝ => p - L * (z - m)) P :=
    (integrable_const p).sub (hzm.const_mul L)
  have hle : φ ≤ᵐ[P] (fun z => p - L * (z - m)) := hr.mono hL
  apply (integral_eq_iff_of_ae_le hi hh hle).mp
  have hright : (∫ z, p - L * (z - m) ∂P) = p := by
    rw [integral_sub (integrable_const p) (hzm.const_mul L),
      integral_const_mul, integral_sub hz (integrable_const m), integral_const, integral_const]
    simp [hmean, probReal_univ]
  rw [hφ, hright]

end Chord

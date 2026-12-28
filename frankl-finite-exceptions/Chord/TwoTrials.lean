module

public import Chord.SmallQuota

@[expose] public section

/-! The finite inequality and its equality conditions for two iid summands. -/

open MeasureTheory ProbabilityTheory

namespace Chord

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem iid_bound_two_interior {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin 2 → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hb₀ : 0 < 2 * μ / c - l) (hb₁ : 2 * μ / c - l < 1) :
    P.real {ω | ∑ i, Y i ω ≤ 2 * μ / c - l} < V 2 c l := by
  have hbd : ((2 : ℝ) - 1) * (2 * μ / c - l) ≤ 1 := by
    nlinarith only [hb₁]
  exact iid_bound_small_positive_quota P (by decide) hc hl
    Y hmeas hind hlaw hrange hmean hb₀ hb₁ (by simpa using hbd)

theorem iid_bound_two {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin 2 → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    let b := (2 : ℕ) * μ / c - l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V 2 c l ∧ (0 < V 2 c l → p = V 2 c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ 2 ∧ candidate 2 c l k = V 2 c l) := by
  let b := (2 : ℝ) * μ / c - l
  let p := P.real {ω | ∑ i, Y i ω ≤ b}
  change p ≤ V 2 c l ∧ (0 < V 2 c l → p = V 2 c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ 2 ∧ candidate 2 c l k = V 2 c l)
  rcases lt_trichotomy b 0 with hb | hb | hb
  · obtain ⟨hp, hV⟩ := iid_bound_negative_quota P hc hl Y
      (fun i => (hrange i).mono fun _ h => h.1) hb
    change p = 0 at hp
    rw [hp]
    exact ⟨hV, fun hpos heq => (hpos.ne heq).elim⟩
  · have h := iid_bound_zero_quota P (d := 2) (by decide) hc hl Y hmeas hind hlaw hrange hmean
      (by simpa using hb)
    dsimp only at h
    dsimp only [p]
    rw [hb]
    exact ⟨h.1, fun hpos heq => by
      obtain ⟨hy, hfeas, hv⟩ := h.2 hpos heq
      exact ⟨hy, 0, by simp, by simpa using hfeas, hv⟩⟩
  · have hstrict : p < V 2 c l := by
      by_cases h : b < 1
      · exact iid_bound_two_interior P hc hl Y hmeas hind hlaw hrange hmean hb h
      · have hge : (2 : ℝ) - 1 ≤ b := by linarith
        exact iid_bound_upper_quota P (d := 2) (by decide) hc hl Y hmeas hrange hmean
          (by simpa using hge)
    exact ⟨hstrict.le, fun _ heq => (hstrict.ne heq).elim⟩

end Chord

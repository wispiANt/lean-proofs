module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

@[expose] public section

open Finset Filter
open scoped Topology

namespace WindowRanks

/-- The relative error from the two stopping ranks becomes absolute
in finite probability once the linear perturbation is tight. -/
theorem rounding_absolute_error_of_relative
    {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w Z T : (i : ℕ) → Ω i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hTight : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop,
      (∑ a, if A < |Z i a| then w i a else 0) ≤ ε)
    (hRel : ∀ η : ℝ, 0 < η → Tendsto (fun i => ∑ a,
      if η * (1 + |T i a|) < |T i a - Z i a| then w i a else 0) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun i =>
      ∑ a, if δ < |T i a - Z i a| then w i a else 0) atTop (𝓝 0) := by
  intro δ hδ
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun i => hb.trans_le
      (sum_nonneg fun a _ => by split_ifs <;> simp [hw i a])
  · intro b hb
    obtain ⟨A,hA,hAt⟩ := hTight (b/2) (by positivity)
    let η := min (1/2 : ℝ) (δ / (2*A+2))
    have hD : 0 < 2*A+2 := by linarith only [hA]
    have hη : 0 < η := lt_min (by norm_num) (div_pos hδ hD)
    have hη₁ : η ≤ 1/2 := min_le_left _ _
    have hη₂ : η * (2*A+2) ≤ δ := (le_div_iff₀ hD).mp (min_le_right _ _)
    filter_upwards [hAt,(tendsto_order.mp (hRel η hη)).2 (b/2) (by positivity)] with i hAi hRi
    have hEvent (a : Ω i) (he : δ < |T i a - Z i a|) :
        A < |Z i a| ∨ η * (1 + |T i a|) < |T i a - Z i a| := by
      by_contra! H
      have hTriangle : |T i a| ≤ |T i a - Z i a| + |Z i a| := by
        convert abs_add_le (T i a - Z i a) (Z i a) using 2
        ring
      have hFirst := mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ 1 + |T i a| by positivity)
      have hBound : |T i a| ≤ 2*A+1 := by linarith only [H.1,H.2,hTriangle,hFirst]
      have hSecond := mul_le_mul_of_nonneg_left
        (show 1 + |T i a| ≤ 2*A+2 by linarith only [hBound]) hη.le
      exact (not_lt_of_ge (H.2.trans (hSecond.trans hη₂))) he
    have hSum :
        (∑ a, if δ < |T i a - Z i a| then w i a else 0) ≤
          (∑ a, if A < |Z i a| then w i a else 0) +
            (∑ a, if η * (1 + |T i a|) < |T i a - Z i a| then w i a else 0) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro a _
      by_cases he : δ < |T i a - Z i a|
      · rcases hEvent a he with h | h
        · simp only [he,h,ite_true]
          exact le_add_of_nonneg_right (by split_ifs <;> simp [hw i a])
        · simp only [he,h,ite_true]
          exact le_add_of_nonneg_left (by split_ifs <;> simp [hw i a])
      · simp only [he,ite_false]
        exact add_nonneg (by split_ifs <;> simp [hw i a]) (by split_ifs <;> simp [hw i a])
    linarith only [hSum,hAi,hRi]

end WindowRanks

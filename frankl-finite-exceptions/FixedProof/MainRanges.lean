module

public import FixedProof.RangeTwo

@[expose] public section

open Finset
open FranklLarge (Admissible best IsBestFrankl)

namespace Last

/-- The reference width, in the original parameters. -/
noncomputable def rangeWidth (r n k t : ℕ) : ℝ :=
  (n : ℝ) * t / (((r - 1) * n - r * k) + t + t)

/-- The Main Theorem in range (II), including all equality cases. -/
theorem main_range_two {r : ℕ} (hr : 3 ≤ r) :
    ∃ a : ℕ, ∀ C₁ : ℝ, 0 < C₁ → ∃ T : ℕ,
      ∀ n k t : ℕ, T ≤ t → 1 ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
        (t : ℝ) * (((r - 1) * n - r * k) + t + t) < C₁ * n * Real.log t →
        (t : ℝ) ^ (9 / 4 : ℝ) < rangeWidth r n k t →
        Real.log (2 * rangeWidth r n k t) ≤ (t : ℝ) ^ (1 / (16 * (a + 4)) : ℝ) →
        (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
        ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
          F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  obtain ⟨a, H⟩ := range_two_blocks hr
  refine ⟨a, fun C₁ hC₁ => ?_⟩
  obtain ⟨T, H⟩ := H C₁ hC₁
  refine ⟨T, fun n k t hT ht htk hk hR hw hl => LargeR.unique hr ht htk hk fun G hG hs => ?_⟩
  by_contra hG'
  obtain ⟨x, rfl, rfl, xu, hx⟩ := situation_of hr ht htk hk hG hs hG'
  have eu : (x.u : ℝ) + x.t + x.t = 2 * (x.t : ℝ) + x.u := by ring
  have ew : rangeWidth r x.n k x.t = x.w := by unfold rangeWidth Data.w; rw [← xu, eu]
  rw [← xu, eu] at hR
  rw [ew] at hw hl
  obtain ⟨m, K, hm, hmn, hF⟩ := H x hT (by
    unfold Data.Range
    convert hR using 2 <;> ring) hw hl
  exact hx ⟨K, inside x.n m, by rw [card_inside hmn, hm], hF⟩

/-- The shifted-family conclusion needed in range (III). -/
def RangeThreeBlocks (r : ℕ) (a : ℕ) (C₁ : ℝ) : Prop :=
  ∃ T : ℕ, ∀ x : Situation r, T ≤ x.t → x.Range C₁ →
    (x.t : ℝ) ^ (1 / (16 * (a + 4)) : ℝ) < Real.log (2 * x.w) →
    ∃ m K : ℕ, m = x.t + r * K ∧ m ≤ x.n ∧ x.F = block x.n x.d m K

/-- Assembly of §19 from the completed ranges and the shifted-family conclusion in range (III). -/
theorem main_of_range_three {r : ℕ} (hr : 3 ≤ r)
    (third : ∀ (a : ℕ) (C₁ : ℝ), 0 < C₁ → RangeThreeBlocks r a C₁)
    (C₁ : ℝ) (hC₁ : 0 < C₁) : MainTheorem r C₁ := by
  obtain ⟨T1, one⟩ := main_range_one hr C₁
  obtain ⟨a, two⟩ := main_range_two hr
  obtain ⟨T2, two⟩ := two C₁ hC₁
  obtain ⟨T3, three⟩ := third a C₁ hC₁
  refine ⟨max T1 (max T2 T3), fun n k t hT ht htk hk hR => ?_⟩
  by_cases h1 : rangeWidth r n k t ≤ (t : ℝ) ^ (9 / 4 : ℝ)
  · exact one n k t ((le_max_left _ _).trans hT) ht htk hk hR h1
  by_cases h2 : Real.log (2 * rangeWidth r n k t) ≤ (t : ℝ) ^ (1 / (16 * (a + 4)) : ℝ)
  · exact two n k t ((le_max_left _ _).trans ((le_max_right _ _).trans hT)) ht htk hk hR (lt_of_not_ge h1) h2
  refine LargeR.unique hr ht htk hk fun G hG hs => ?_
  by_contra hG'
  obtain ⟨x, rfl, rfl, xu, hx⟩ := situation_of hr ht htk hk hG hs hG'
  have eu : (x.u : ℝ) + x.t + x.t = 2 * (x.t : ℝ) + x.u := by ring
  have ew : rangeWidth r x.n k x.t = x.w := by unfold rangeWidth Data.w; rw [← xu, eu]
  rw [← xu, eu] at hR
  rw [ew] at h2
  obtain ⟨m, K, hm, hmn, hF⟩ := three x
    ((le_max_right _ _).trans ((le_max_right _ _).trans hT)) (by
      unfold Data.Range
      convert hR using 2 <;> ring) (lt_of_not_ge h2)
  exact hx ⟨K, inside x.n m, by rw [card_inside hmn, hm], hF⟩

end Last

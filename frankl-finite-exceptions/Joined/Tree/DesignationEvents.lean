module

public import Joined.Tree.DesignationMarginal

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Apply the likelihood bound to an actual event of the weighted
marked-set and uniform completion experiment. -/
theorem weighted_pool_event_bound (A : Finset α) (w : α → ℝ)
    (k j i : ℕ) (hk : k ≤ A.card) (hj : j ≤ A.card - k) (hi : i ≤ k)
    (hw : ∀ x ∈ A, 0 < w x) (E : Finset α → Prop) [DecidablePred E]
    (V : ℝ)
    (hV : smean A k (fun T =>
      (Real.exp (logCellLikelihood A w j i T) /
        smean A k (fun S => Real.exp (logCellLikelihood A w j i S)) - 1)^2) ≤ V) :
    let p := smean A k (fun T => if E T then 1 else 0)
    wmean A w (j + i) (fun S => 𝔼 T ∈ (A.powersetCard k).filter
        (fun T => (S ∩ T).card = i), if E T then 1 else 0) ≤
      p + Real.sqrt p * Real.sqrt V := by
  intro p
  let P := A.powersetCard k
  let μ : Finset α → ℝ := fun _ => 1 / P.card
  let W := fun T => Real.exp (logCellLikelihood A w j i T)
  let Λ := fun T => W T / smean A k W
  let φ := fun T => if E T then (1 : ℝ) else 0
  have havg (u : Finset α → ℝ) :
      (∑ x ∈ P, μ x * u x) = smean A k u := by
    rw [smean, expect_eq_sum_div_card]
    change _ = (∑ x ∈ P, u x) / _
    rw [← mul_sum, one_div_mul_eq_div]
  have he (u : Finset α → ℝ) :
      (∑ x ∈ P.filter E, μ x * u x) = smean A k (fun T => u T * φ T) := by
    rw [← havg, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : E T <;> simp [φ, h]
  have hmass : ∑ T ∈ P.filter E, μ T = p := by
    have h := he (fun _ => 1)
    simpa [p, φ] using h
  have ht := tilted_failure_le P E μ Λ (fun _ _ => by dsimp [μ]; positivity)
  rw [he Λ, hmass, havg] at ht
  rw [weighted_pool_marginal A w φ k j i hk hj hi hw]
  change smean A k (fun T => W T * φ T) / smean A k W ≤ p + Real.sqrt p * Real.sqrt V
  have hnormal : smean A k (fun T => Λ T * φ T) =
      smean A k (fun T => W T * φ T) / smean A k W := by
    simp only [Λ, div_mul_eq_mul_div, smean, expect_eq_sum_div_card, ← sum_div, div_right_comm]
  rw [← hnormal]
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV)
    (Real.sqrt_nonneg _)) _)

/-- The factor multiplying the squared population weight norm in
§25.3(b) has order b/r for a pool of b rows. This form keeps the
actual number of labels inspected in the chosen part. -/
theorem pool_exposure_scale (m k b r : ℕ) (g : ℝ) (hr : 0 < r)
    (hm : (r : ℝ) * g / 2 ≤ m) (hk : (k : ℝ) ≤ 2 * b * g)
    (hrest : m ≤ 3 * (m - k)) (hkm : k ≤ m) :
    (k : ℝ) / (m + 1 - k : ℕ) ≤ 12 * b / r := by
  have hrest' : (m : ℝ) ≤ 3 * (m - k : ℕ) := by exact_mod_cast hrest
  have hc : (m - k : ℕ) ≤ m + 1 - k := by omega
  have hc' : ((m - k : ℕ) : ℝ) ≤ (m + 1 - k : ℕ) := by exact_mod_cast hc
  have hden : (r : ℝ) * g / 6 ≤ (m + 1 - k : ℕ) := by linarith
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < (m + 1 - k : ℕ) := by exact_mod_cast (show 0 < m + 1 - k by omega)
  rw [div_le_div_iff₀ hpos hr']
  have h₁ := mul_le_mul_of_nonneg_right hk hr'.le
  have h₂ := mul_le_mul_of_nonneg_left hden (show 0 ≤ 12 * (b : ℝ) by positivity)
  nlinarith only [h₁, h₂]

end WindowTree

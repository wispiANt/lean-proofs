module

public import Mathlib.Tactic
public import Joined.Window.Defs

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- Finite halfspace transfer after changing the score. The comparison does
not assume the old or the new score has no atom at zero. -/
theorem halfspace_l1_transfer {Ω : Type*} (S : Finset Ω) (x y : Ω → ℝ) (δ : ℝ)
    (hδ : 0 < δ) :
    expectation S (fun a => |(if 0 ≤ x a then (1 : ℝ) else 0) - (if 0 ≤ y a then 1 else 0)|) ≤
      expectation S (fun a => if |x a| ≤ δ then (1 : ℝ) else 0) +
        expectation S (fun a => (x a - y a)^2) / δ^2 := by
  classical
  unfold expectation
  rw [div_div, mul_comm (S.card : ℝ), ← div_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hp : 0 ≤ (x a - y a)^2 / δ^2 := by positivity
  by_cases hband : |x a| ≤ δ
  · rw [ite_eq_left hband]
    by_cases hx : 0 ≤ x a <;> by_cases hy : 0 ≤ y a <;> simp only [hx, hy] <;> norm_num <;> linarith
  · rw [ite_eq_right hband, zero_add]
    by_cases hx : 0 ≤ x a <;> by_cases hy : 0 ≤ y a
    · simpa [hx, hy] using hp
    · have he : δ ≤ |x a - y a| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x a - y a)]
        rw [abs_of_nonneg hx] at hband
        linarith
      rw [ite_eq_left hx, ite_eq_right hy, sub_zero, abs_one, le_div_iff₀ (by positivity), one_mul,
        ← sq_abs (x a - y a)]
      exact (sq_le_sq₀ hδ.le (abs_nonneg _)).2 he
    · have he : δ ≤ |x a - y a| := by
        rw [abs_of_nonpos (by linarith : x a - y a ≤ 0)]
        rw [abs_of_nonpos (le_of_not_ge hx)] at hband
        linarith
      rw [ite_eq_right hx, ite_eq_left hy, zero_sub, abs_neg, abs_one, le_div_iff₀ (by positivity),
        one_mul, ← sq_abs (x a - y a)]
      exact (sq_le_sq₀ hδ.le (abs_nonneg _)).2 he
    · simpa [hx, hy] using hp

/-- The halfspace comparison needed after the embedding and score alignment.
Choose the band radius before taking the limit on the squared displacement. -/
theorem halfspace_l1_transfer_tendsto {Ω : ℕ → Type*}
    (S : (i : ℕ) → Finset (Ω i)) (x y : (i : ℕ) → Ω i → ℝ)
    (hband : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      expectation (S i) (fun a => if |x i a| ≤ δ then (1 : ℝ) else 0) ≤ C * δ)
    (hmoment : Tendsto (fun i => expectation (S i) (fun a => (x i a - y i a)^2)) atTop (𝓝 0)) :
    Tendsto (fun i => expectation (S i) (fun a =>
      |(if 0 ≤ x i a then (1 : ℝ) else 0) - (if 0 ≤ y i a then 1 else 0)|)) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hball⟩ := hband
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (4 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδC : C * δ = ε / 4 := by dsimp [δ]; field_simp
  have hmoment' := hmoment.eventually (gt_mem_nhds (show 0 < ε * δ^2 / 2 by positivity))
  filter_upwards [hball δ hδ, hmoment'] with i hb hm
  have hi := halfspace_l1_transfer (S i) (x i) (y i) δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    unfold expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))]
  have hm' : expectation (S i) (fun a => (x i a - y i a)^2) / δ^2 < ε / 2 := by
    exact (div_lt_iff₀ (by positivity)).2 (by linarith only [hm])
  linarith only [hi, hb, hm', hδC, hε]

end Window.Location

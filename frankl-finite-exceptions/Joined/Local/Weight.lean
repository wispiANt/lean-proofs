module

public import Joined.NodeVariance

@[expose] public section

/-! Bounds for the weight of the trial of (33.2). It is at most 2 and bounded below near 0, so it meets
the conditions of `WideStop` with `W = 2` and `c = exp (-256)`. -/

open Finset Window Window.Pairs
open scoped NNReal BigOperators

namespace WindowLocal

theorem contrast_weight_bounds {a d : ℝ} {v : ℝ≥0} (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d)
    (hd' : d ≤ 24) (hv : (v:ℝ) ≤ 1/96) (t : ℝ) :
    contrastWeight a d v t ∈ Set.Icc (0:ℝ) 2 ∧
      (|t| ≤ 4 → Real.exp (-256) ≤ contrastWeight a d v t) := by
  have hv0 : (0:ℝ) ≤ v := v.2
  have hdv : d * v ≤ 1/4 := by nlinarith
  have hdv0 : 0 ≤ d * v := mul_nonneg hd hv0
  have hB : 3/4 ≤ pairDenominator a d v := by
    unfold pairDenominator
    nlinarith [mul_nonneg hdv0 (sq_nonneg a)]
  set B := pairDenominator a d v with hBdef
  have hB0 : 0 < B := by linarith
  have hq0 : 0 ≤ d * contrastVariance a v / B := by unfold contrastVariance; positivity
  have hq : d * contrastVariance a v / B ≤ 3 := by
    rw [div_le_iff₀ hB0]
    unfold contrastVariance
    nlinarith
  have hs1 : 1 ≤ Real.sqrt (1 + d * contrastVariance a v / B) := Real.one_le_sqrt.mpr (by linarith)
  have hs2 : Real.sqrt (1 + d * contrastVariance a v / B) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have he : 0 ≤ d * t^2 / (2 * B) := by positivity
  have hw : contrastWeight a d v t = Real.sqrt (1 + d * contrastVariance a v / B) *
      Real.exp (-(d * t^2) / (2 * B)) := rfl
  rw [hw]
  refine ⟨⟨by positivity, ?_⟩, fun ht => ?_⟩
  · have h1 : Real.exp (-(d * t^2) / (2 * B)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]; linarith
    nlinarith [Real.exp_pos (-(d * t^2) / (2 * B))]
  · have h1 : t^2 ≤ 16 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have h2 : d * t^2 ≤ 384 := by nlinarith [sq_nonneg t]
    have h3 : Real.exp (-256) ≤ Real.exp (-(d * t^2) / (2 * B)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      linarith
    exact h3.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs1)

/-- The variance of the free labels is at most `S²/P²`. -/
theorem node_variance_le {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : univ.map τ ⊆ Iᶜ)
    (c : Fin n → ℝ) (hc : ∑ x ∈ I, c x = 0) (hd : ∑ x ∈ Iᶜ, c x = 0)
    {r P S C : ℝ} (hr : 1 ≤ r) (hp : 0 < P) (hC : 0 ≤ C) (hb : ∀ x, |c x| ≤ C)
    (hs : (∑ x, c x^2) ≤ r*S^2) : (nodeVariance σ τ c r P : ℝ) ≤ S^2 / P^2 := by
  obtain ⟨-, -, -, -, hV, hv, -⟩ := node_variance σ τ I hin hout c hc hd r P S C 0 hr hp hC le_rfl hb
    hs (by rw [mul_zero, zero_mul]; positivity)
  rw [hv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ 1 / r := by positivity
  have h2 : 0 ≤ (∑ x, nodeCentered σ c x^2) + ∑ y, nodeCentered τ c y^2 := by positivity
  have h3 : (1 - 1/r) * ((∑ x, nodeCentered σ c x^2) + ∑ y, nodeCentered τ c y^2) ≤ r * S^2 := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg P)]

end WindowLocal

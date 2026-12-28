module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The deterministic propagation of count errors along a split path (§3.2). -/

open Finset

noncomputable section

namespace Diffuse

private def geometricWeight (b : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => w k + b * geometricWeight b w k

private def backWeight (n : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  geometricWeight (8 / 9) (fun k => w (n - 1 - k)) (n - i)

private theorem backWeight_last (n : ℕ) (w : ℕ → ℝ) : backWeight n w n = 0 := by
  simp [backWeight, geometricWeight]

private theorem backWeight_rec {n i : ℕ} (hi : i < n) (w : ℕ → ℝ) :
    backWeight n w i = w i + (8 / 9) * backWeight n w (i + 1) := by
  unfold backWeight
  have he : n - i = (n - (i + 1)) + 1 := by omega
  conv_lhs => rw [he, geometricWeight]
  rw [show n - 1 - (n - (i + 1)) = i by omega]

private theorem geometricWeight_bounds (w : ℕ → ℝ) (k : ℕ)
    (hw : ∀ i < k, 0 ≤ w i ∧ w i ≤ 1) : 0 ≤ geometricWeight (8 / 9) w k ∧
      geometricWeight (8 / 9) w k ≤ 9 := by
  induction k with
  | zero => norm_num [geometricWeight]
  | succ k ih =>
    have hk := hw k k.lt_succ_self
    have h := ih (fun i hi => hw i (hi.trans k.lt_succ_self))
    rw [geometricWeight]
    constructor <;> linarith [hk.1, hk.2, h.1, h.2]

private theorem backWeight_bounds {n : ℕ} (w : ℕ → ℝ) (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ 1)
    (i : ℕ) : 0 ≤ backWeight n w i ∧ backWeight n w i ≤ 9 := by
  apply geometricWeight_bounds
  intro k hk
  exact hw _ (by omega)

/-- The square of the next count error contracts along a balanced split,
up to a fixed multiple of the innovation square. -/
theorem bridge_child_energy (ρ t e : ℝ) (hρ : ρ ^ 2 ≤ 2 / 3) :
    (ρ * t + e) ^ 2 ≤ (8 / 9) * t ^ 2 + 4 * e ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hρ (sq_nonneg t)
  nlinarith [sq_nonneg (ρ * t - 3 * e)]

/-- One choice of weights works for all realizations of the count path. -/
theorem bridge_path_energy_uniform (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ v : ℕ → ℝ, (∀ i < n, 0 ≤ v i ∧ v i ≤ 9) ∧
      (∑ i ∈ range n, v i) ≤ 9 * ∑ i ∈ range n, w i ∧
      ∀ (ρ T ξ : ℕ → ℝ), (∀ i < n, ρ i ^ 2 ≤ 2 / 3) →
        T 0 = 0 → (∀ i < n, T (i + 1) = ρ i * T i + ξ i) →
        (∑ i ∈ range n, w i * T (i + 1) ^ 2) ≤ 4 * ∑ i ∈ range n, v i * ξ i ^ 2 := by
  let v := backWeight n w
  have hv := backWeight_bounds w hw
  have hrec' (i : ℕ) (hi : i < n) : v i = w i + (8 / 9) * v (i + 1) :=
    backWeight_rec hi w
  have hshift (q : ℕ → ℝ) : (∑ i ∈ range n, q (i + 1)) =
      (∑ i ∈ range n, q i) + q n - q 0 := by
    have h := sum_range_succ' q n
    rw [sum_range_succ] at h
    linarith
  have hvsum : (∑ i ∈ range n, v i) =
      (∑ i ∈ range n, w i) + (8 / 9) * ∑ i ∈ range n, v (i + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i hi => hrec' i (mem_range.mp hi))
  have hvn : v n = 0 := backWeight_last n w
  refine ⟨v, fun i _ => hv i, ?_, ?_⟩
  · rw [hshift, hvn] at hvsum
    linarith [(hv 0).1]
  · intro ρ T ξ hρ hzero hrec
    have hchild : (∑ i ∈ range n, v i * T (i + 1) ^ 2) ≤
        ∑ i ∈ range n, v i * ((8 / 9) * T i ^ 2 + 4 * ξ i ^ 2) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [hrec i hi']
      exact mul_le_mul_of_nonneg_left (bridge_child_energy _ _ _ (hρ i hi')) (hv i).1
    have hleft : (∑ i ∈ range n, v i * T (i + 1) ^ 2) =
        (∑ i ∈ range n, w i * T (i + 1) ^ 2) +
          (8 / 9) * ∑ i ∈ range n, v (i + 1) * T (i + 1) ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [hrec' i (mem_range.mp hi)]
      ring
    have hright : (∑ i ∈ range n, v i * ((8 / 9) * T i ^ 2 + 4 * ξ i ^ 2)) =
        (8 / 9) * (∑ i ∈ range n, v i * T i ^ 2) + 4 * ∑ i ∈ range n, v i * ξ i ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    rw [hleft, hright, hshift (fun i => v i * T i ^ 2), hvn, hzero] at hchild
    linarith

/-- The total weighted count-error energy is controlled by weighted
innovation energy, with uniformly bounded weights and total weight at
most nine times the original total. -/
theorem bridge_path_energy (n : ℕ) (w ρ T ξ : ℕ → ℝ)
    (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ 1)
    (hρ : ∀ i < n, ρ i ^ 2 ≤ 2 / 3)
    (hzero : T 0 = 0) (hrec : ∀ i < n, T (i + 1) = ρ i * T i + ξ i) :
    ∃ v : ℕ → ℝ, (∀ i < n, 0 ≤ v i ∧ v i ≤ 9) ∧
      (∑ i ∈ range n, v i) ≤ 9 * ∑ i ∈ range n, w i ∧
      (∑ i ∈ range n, w i * T (i + 1) ^ 2) ≤ 4 * ∑ i ∈ range n, v i * ξ i ^ 2 := by
  obtain ⟨v,hv,hvsum,henergy⟩ := bridge_path_energy_uniform n w hw
  exact ⟨v,hv,hvsum,henergy ρ T ξ hρ hzero hrec⟩

end Diffuse

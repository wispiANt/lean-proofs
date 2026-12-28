module

public import Joined.Last.Avg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import FixedProof.Scale

@[expose] public section

open Finset
open scoped BigOperators

namespace Curved

private theorem range_geometric_linear (m : ℕ) :
    (∑ i ∈ range m, (((i : ℝ) + 3) / 2 ^ i)) ≤ 8 := by
  have h (m : ℕ) : (∑ i ∈ range m, (((i : ℝ) + 3) / 2 ^ i)) =
      8 - ((m : ℝ) + 4) * 2 / 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ, Nat.cast_succ]
      field_simp
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

set_option maxHeartbeats 850000 in
/-- A moving rank window pays only a constant times the fixed-window
variance scale after weighting by the residual charge. The exponent
is chosen independently of the clipping threshold. -/
theorem moving_window_weighted_sq {n m : ℕ} (y U : Equiv.Perm (Fin n) → ℝ)
    (V : ℕ → Equiv.Perm (Fin n) → ℝ) {a C E : ℝ}
    (a0 : 0 ≤ a) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (M : ℕ) (bound : ∀ σ ∈ Last.sides n m, ⌊|y σ|⌋₊ < M)
    (window : ∀ σ ∈ Last.sides n m, U σ ^ 2 ≤ V ⌊|y σ|⌋₊ σ ^ 2)
    (variance : ∀ i < M, Last.avg n m (fun σ => V i σ ^ 2) ≤ E * ((i : ℝ) + 3)) :
    Last.avg n m (fun σ => weight a (y σ) * Real.exp (-C * |y σ|) * U σ ^ 2) ≤ 8 * E := by
  have shape (σ : Equiv.Perm (Fin n)) :
      weight a (y σ) * Real.exp (-C * |y σ|) ≤ 1 / 2 ^ ⌊|y σ|⌋₊ := by
    have w : weight a (y σ) ≤ 1 := Real.exp_le_one_iff.mpr
      (by have := mul_nonneg a0 (sq_nonneg (y σ)); linarith)
    let i := ⌊|y σ|⌋₊
    have hi : (i : ℝ) ≤ |y σ| := Nat.floor_le (abs_nonneg _)
    have hex : Real.exp (-C * |y σ|) ≤ Real.exp (-(i : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hi, mul_nonneg (sub_nonneg.mpr hC) (abs_nonneg (y σ))])
    have einv : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
    have e : Real.exp (-(i : ℝ)) = Real.exp (-1) ^ i := by rw [← Real.exp_nat_mul]; congr 1 <;> ring
    calc
      _ ≤ Real.exp (-C * |y σ|) := mul_le_of_le_one_left (Real.exp_pos _).le w
      _ ≤ _ := hex.trans (by
        change Real.exp (-(i : ℝ)) ≤ 1 / (2 : ℝ) ^ i
        rw [e, ← show (1 / (2 : ℝ)) ^ i = 1 / (2 : ℝ) ^ i by rw [div_pow, one_pow]]
        exact pow_le_pow_left₀ (Real.exp_pos _).le einv _)
  have point (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ Last.sides n m) :
      weight a (y σ) * Real.exp (-C * |y σ|) * U σ ^ 2 ≤
        ∑ i ∈ range M, (1 / (2 : ℝ) ^ i) * V i σ ^ 2 := by
    exact (mul_le_mul (shape σ) (window σ hσ) (sq_nonneg _) (by positivity)).trans
      (single_le_sum (f := fun i => (1 / (2 : ℝ) ^ i) * V i σ ^ 2) (fun _ _ => by positivity) (mem_range.mpr (bound σ hσ)))
  refine (Last.avg_mono point).trans ?_
  rw [Last.avg_sum]
  simp_rw [Last.avg_mul]
  calc
    _ ≤ ∑ i ∈ range M, (1 / (2 : ℝ) ^ i) * (E * ((i : ℝ) + 3)) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (variance i (mem_range.mp hi)) (by positivity)
    _ = E * ∑ i ∈ range M, (((i : ℝ) + 3) / 2 ^ i) := by
      rw [mul_sum]
      apply sum_congr rfl fun i _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (range_geometric_linear M) hE).trans_eq (mul_comm _ _)

end Curved

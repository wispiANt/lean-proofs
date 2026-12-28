module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Joined.Recover.HitLog

@[expose] public section

open Finset

namespace Window.Recover

/-- The geometric summation step of §10.2. For the left tail, take the
weights in descending index order. -/
theorem width_tail_of_ratios (f : ℕ → ℝ) (q : ℝ) (h0 : 0 ≤ q) (hq : q < 1)
    (J D N : ℕ) (hf : 0 ≤ f J)
    (hstep : ∀ i < D + N, f (J + i + 1) ≤ q * f (J + i)) :
    ∑ i ∈ range N, f (J + (D + i)) ≤ q ^ D * f J / (1 - q) := by
  have hbound (i : ℕ) (hi : i ≤ D + N) : f (J + i) ≤ q ^ i * f J := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        f (J + (i + 1)) ≤ q * f (J + i) := by
          rw [← Nat.add_assoc]
          exact hstep i (by omega)
        _ ≤ q * (q ^ i * f J) := mul_le_mul_of_nonneg_left (ih (by omega)) h0
        _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ∑ i ∈ range N, q ^ (D + i) * f J :=
      sum_le_sum fun i hi => hbound _ (by have := mem_range.mp hi; omega)
    _ = (∑ i ∈ range N, q ^ i) * (q ^ D * f J) := by
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => by rw [pow_add]; ring)
    _ ≤ (1 / (1 - q)) * (q ^ D * f J) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg h0 _) hf)
      simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 hq)
    _ = _ := by ring

end Window.Recover

module

public import Joined.Last.Avg
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Finset

namespace Last.Signs

variable {n m : ℕ}

theorem avg_square_cs (a b : Equiv.Perm (Fin n) → ℝ) :
    |avg n m (fun σ => a σ * b σ)| ≤ √(avg n m (fun σ => a σ ^ 2)) *
      √(avg n m (fun σ => b σ ^ 2)) := by
  rw [← Real.sqrt_mul (avg_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (avg_mul_sq_le a b)

theorem weighted_residual (density U Z : Equiv.Perm (Fin n) → ℝ)
    {a variance residual : ℝ}
    (hvar : avg n m (fun σ => (density σ - 1) ^ 2) ≤ variance)
    (hres : avg n m (fun σ => (U σ - a * Z σ) ^ 2) ≤ residual) :
    |avg n m (fun σ => density σ * U σ) - avg n m U -
      a * (avg n m (fun σ => density σ * Z σ) - avg n m Z)| ≤
      √variance * √residual := by
  have eq : avg n m (fun σ => (density σ - 1) * (U σ - a * Z σ)) =
      avg n m (fun σ => density σ * U σ) - avg n m U -
        a * (avg n m (fun σ => density σ * Z σ) - avg n m Z) := by
    calc
      _ = avg n m (fun σ => (density σ * U σ - U σ) -
          a * (density σ * Z σ - Z σ)) := avg_congr fun σ _ => by ring
      _ = _ := by rw [avg_sub, avg_mul, avg_sub, avg_sub]
  rw [← eq]
  have cv : 0 ≤ avg n m (fun σ => (density σ - 1) ^ 2) :=
    avg_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ √(avg n m (fun σ => (density σ - 1) ^ 2)) *
        √(avg n m (fun σ => (U σ - a * Z σ) ^ 2)) := avg_square_cs _ _
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hvar) (Real.sqrt_le_sqrt hres)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Transfer a nonnegative row statistic with a bounded marginal ratio. -/
theorem transfer_row_moment (density U : Equiv.Perm (Fin n) → ℝ)
    {bound M : ℝ} (hbound : 0 ≤ bound)
    (cap : ∀ σ ∈ sides n m, density σ ≤ bound)
    (hU : ∀ σ ∈ sides n m, 0 ≤ U σ) (moment : avg n m U ≤ M) :
    avg n m (fun σ => density σ * U σ) ≤ bound * M := by
  calc
    _ ≤ avg n m (fun σ => bound * U σ) :=
      avg_mono fun σ hσ => mul_le_mul_of_nonneg_right (cap σ hσ) (hU σ hσ)
    _ = bound * avg n m U := avg_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left moment hbound

end Last.Signs

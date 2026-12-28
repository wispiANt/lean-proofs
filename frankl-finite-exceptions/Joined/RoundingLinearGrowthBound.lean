module

public import Joined.LinearTerminalGrowth

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Under a sparse terminal slice, each added observation costs at
most four inverse population sizes times the coefficient energy. -/
theorem rounding_linear_growth_bound {n k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hl : l+l ≤ n) (c : Fin n → ℝ) (hc : ∑ x, c x = 0) :
    let s : ℝ := ((n-k : ℕ) : ℝ)/((n-l : ℕ) : ℝ)
    (𝔼 p : Equiv.Perm (Fin n),
      (s*score c (orderedPrefix p l)-score c (orderedPrefix p k))^2) ≤
      (4*((l-k : ℕ) : ℝ)/(n : ℝ))*(∑ x, (c x)^2) := by
  intro s
  have hn : l < n := by omega
  rw [show (𝔼 p : Equiv.Perm (Fin n),
      (s*score c (orderedPrefix p l)-score c (orderedPrefix p k))^2) =
      ((n-k : ℕ) : ℝ)*((l-k : ℕ) : ℝ)/(((n : ℝ)-1)*((n-l : ℕ) : ℝ))*(∑ x, (c x)^2)
    from centered_linear_terminal_growth hk hkl hn c hc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hp : 0 < ((n : ℝ)-1) := by linarith
  have hL : 0 < ((n-l : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-l by omega)
  have hHalf : (n : ℝ) ≤ 2*((n-l : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2*(n-l) by omega)
  have hNum : (((n-k : ℕ) : ℝ)) ≤ 2*((n-l : ℕ) : ℝ) :=
    (by exact_mod_cast Nat.sub_le n k : ((n-k : ℕ) : ℝ) ≤ n).trans hHalf
  have h₁ : ((n-k : ℕ) : ℝ)/((n-l : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hL).mpr hNum
  have h₂ : 1/((n : ℝ)-1) ≤ 2/(n : ℝ) :=
    (div_le_div_iff₀ hp hn₀).mpr (by linarith)
  calc
    _ = (((n-k : ℕ) : ℝ)/((n-l : ℕ) : ℝ))*(1/((n : ℝ)-1))*((l-k : ℕ) : ℝ) := by
      field_simp <;> ring
    _ ≤ 2*(2/(n : ℝ))*((l-k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (by positivity)
    _ = _ := by ring

end WindowRanks

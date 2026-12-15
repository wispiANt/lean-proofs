module

public import Sumset.Peaks
public import Sumset.Probability

@[expose] public section

open Finset
open scoped Pointwise
namespace Sumsets.Four

/-- The strict cutoff in the direct count agrees with failure of maximality. -/
theorem U_eq_failures (q : ℕ) : U q = Packing.failures 2 4 q := by
  unfold U Packing.failures
  congr 1
  apply filter_congr
  intro X hX
  have he := nsmul_eq_sumsOf_setVec 2 (mem_powersetCard.mp hX).2
  rw [two_nsmul] at he ⊢
  rw [he]
  have hm : M 2 4 = 10 := by decide
  have hu := card_sumsOf_le 2 (by decide : 1 ≤ 4) (setVec 4 X)
  omega

/-- The normalization from Question 2 on its entire domain. -/
theorem F_eq_scaled_loss {q : ℕ} (hq : 4 ≤ q) :
    F q = q * (1 - Packing.maximalProbability 2 4 q) := by
  rw [← Packing.loss_eq hq,F,U_eq_failures,Packing.loss,mul_div_assoc]

theorem scaled_peaks (n : ℕ) (hn : 3 ≤ n) :
    let G : ℕ → ℝ := fun q => q * (1 - Packing.maximalProbability 2 4 q)
    G (12*n) < G (12*n+1) ∧ G (12*n+2) < G (12*n+1) := by
  have H := peaks n hn
  rw [F_eq_scaled_loss (by omega : 4 ≤ 12*n),F_eq_scaled_loss (by omega : 4 ≤ 12*n+1),
    F_eq_scaled_loss (by omega : 4 ≤ 12*n+2)] at H
  exact H

end Sumsets.Four

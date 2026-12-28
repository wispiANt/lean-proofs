module

public import Joined.WindowMerge.MergeGain
public import Joined.WindowMerge.OrientationCubic

@[expose] public section

open Finset
namespace WindowMerge
theorem gain_cubic_correction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r d τ : ℝ) (v : ι → ℝ) (hN : 4 ≤ (Fintype.card ι : ℝ))
    (hrd : (Fintype.card ι : ℝ) = r*d) (hr : 0 < r) (hd : 0 < d)
    (hc : ∑ i, v i = 0) (hn : d*(∑ i, v i^2) = (Fintype.card ι : ℝ)-1)
    (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ) :
    |scoreM r v| ≤ τ ∧ |scoreJ r v| ≤ 2*τ ∧
    |d*tripleMean v-(scoreM r v-scoreJ r v)/2| ≤ 6*τ/Fintype.card ι := by
  have hq : ∑ i, v i^2 ≤ r := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  have hM : |scoreM r v| ≤ τ := by
    rw [scoreM,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hq hτ))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [pow_succ',abs_mul,abs_of_nonneg (sq_nonneg (v i))]
    exact mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)
  have hpos : 0 < (Fintype.card ι : ℝ) := by linarith
  have hgap : (∑ i, ∑ j, (v i-v j)^2) = 2*(Fintype.card ι : ℝ)*∑ i, v i^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,hc,mul_zero,sum_const,
      card_univ,nsmul_eq_mul,sub_zero]
    ring
  have hJ : |scoreJ r v| ≤ 2*τ := by
    rw [abs_of_nonneg (show 0 ≤ scoreJ r v by unfold scoreJ; positivity),scoreJ,div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ i, ∑ j, 2*τ*(v i-v j)^2 := by
        apply sum_le_sum; intro i _
        apply sum_le_sum; intro j _
        rw [pow_succ',sq_abs]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hv i,hv j])) (sq_nonneg _)
      _ = 2*τ*(2*(Fintype.card ι : ℝ)*∑ i, v i^2) := by simp_rw [← mul_sum,hgap]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ τ*(Fintype.card ι : ℝ) by positivity)]
  refine ⟨hM,hJ,?_⟩
  rw [triple_average r d v (by linarith) hrd hc]
  exact (triple_average_correction _ _ _ hN).trans (div_le_div_of_nonneg_right (by linarith) hpos.le)
end WindowMerge

module

public import Joined.SampledSquares

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_row_variance {α : Type*} [DecidableEq α] (M : Finset α) (c : α → ℝ)
    (k b : ℕ) (hk : 0 < k) (hb : 2 ≤ b) (hM : M.card = b*k) :
    (𝔼 X ∈ M.powersetCard k, ((∑ i ∈ X, c i) - (∑ i ∈ M, c i)/(b:ℝ))^2) ≤
      (∑ i ∈ M, c i ^ 2)/(b:ℝ) := by
  have hk' : k ≤ M.card := hM.symm ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hm : (1:ℝ) < M.card := by exact_mod_cast (show 1 < M.card by nlinarith)
  have hpos : (0:ℝ) < k := by positivity
  have hb' : (0:ℝ) < b := by positivity
  let μ := labelAverage M c
  let z (x : α) := c x - μ
  have hu : (∑ x ∈ M, c x) = (M.card:ℝ)*μ := by
    unfold μ labelAverage
    rw [mul_div_cancel₀ _ (by linarith)]
  have hz : ∑ x ∈ M, z x = 0 := by
    simp only [z,sum_sub_distrib,sum_const,nsmul_eq_mul,hu,sub_self]
  have hs : ∑ x ∈ M, z x ^ 2 ≤ ∑ x ∈ M, c x ^ 2 := by
    simp only [z,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← sum_mul,← mul_sum]
    rw [hu]
    nlinarith [mul_nonneg (Nat.cast_nonneg M.card : (0:ℝ) ≤ M.card) (sq_nonneg μ)]
  have he (X : Finset α) (_ : X ⊆ M) (hx : X.card = k) :
      ((∑ i ∈ X, c i) - (∑ i ∈ M, c i)/(b:ℝ))^2 = (∑ i ∈ X, z i)^2 := by
    rw [hu,hM,Nat.cast_mul]
    simp only [z,sum_sub_distrib,sum_const,nsmul_eq_mul,hx]
    field_simp
  rw [expect_eq_sum_div_card,card_powersetCard,← smean_eq,smean_congr he,smean_sq hk' hz]
  have hcoef : (k:ℝ)*((M.card:ℝ)-k)/(M.card*((M.card:ℝ)-1)) ≤ 1/(b:ℝ) := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) (sub_pos.mpr hm)) hb']
    have hbk : (M.card:ℝ) = b*(k:ℝ) := by exact_mod_cast hM
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left hk₁ (Nat.cast_nonneg M.card : (0:ℝ) ≤ M.card)]
  refine (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans ?_
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hs hb'.le

end Window.Pairs

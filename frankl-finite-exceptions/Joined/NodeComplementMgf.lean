module

public import Joined.NodePoolChernoff

@[expose] public section

open LastTools WindowSlices
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_complement_mgf {m k : ℕ} (X : Row m) (c : Fin m → ℝ) (C s : ℝ)
    (hk : k ≤ m-X.card) (hx : X.card < m)
    (hc : ∑ x, c x = 0) (hb : ∀ x, |c x| ≤ C) (hs : |s| * (2*C) ≤ 1) :
    (𝔼 Y ∈ (univ \ X).powersetCard k, Real.exp (s*((∑ x ∈ Y, c x) +
      (k:ℝ)/(m-(X.card:ℝ))*(∑ x ∈ X, c x)))) ≤
      Real.exp (s^2*((k:ℝ)/(m-(X.card:ℝ))*(∑ x, c x^2))) := by
  let M := univ \ X
  have hm : M.card = m-X.card := by simp [M,card_sdiff_of_subset]
  have hn : (M.card:ℝ) = m-(X.card:ℝ) := by rw [hm,Nat.cast_sub hx.le]
  have hp : (0:ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  let μ := (∑ x ∈ M, c x)/(M.card:ℝ)
  let z (x : Fin m) := c x - μ
  have hu : (∑ x ∈ M, c x) = (M.card:ℝ)*μ := (mul_div_cancel₀ _ hp.ne').symm
  have hz : ∑ x ∈ M, z x = 0 := by
    simp only [z,sum_sub_distrib,sum_const,nsmul_eq_mul,hu,sub_self]
  have hv : ∑ x ∈ M, z x ^ 2 ≤ ∑ x, c x ^ 2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ M) (fun _ _ _ => sq_nonneg _))
    simp only [z,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← sum_mul,← mul_sum]
    rw [hu]
    nlinarith [mul_nonneg hp.le (sq_nonneg μ)]
  have ha : |μ| ≤ C := by
    unfold μ
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun x _ => hb x).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
  have h := score_bernstein_mgf (by omega : k ≤ M.card) hz
    (fun x _ => (abs_sub _ _).trans (by linarith [hb x])) hs
  rw [← hn]
  refine le_trans ?_ (h.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (div_nonneg (Nat.cast_nonneg k) hp.le)) (sq_nonneg s))))
  have hsum : ∑ x ∈ M, c x = -(∑ x ∈ X, c x) := by
    rw [show M = univ \ X from rfl,sum_sdiff_eq_sub (subset_univ X),hc,zero_sub]
  unfold smean
  apply expect_le_expect
  intro Y hy
  have hy' := (mem_powersetCard.mp hy).2
  simp only [z,sum_sub_distrib,sum_const,nsmul_eq_mul,hy',μ,hsum]
  exact le_of_eq (by congr 2;ring)

end Window.Pairs

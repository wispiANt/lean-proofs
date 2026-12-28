module

public import Joined.NodeGeometricSum

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_large_rank_sum (L b : ℕ) (κ D W R y P : ℝ)
    (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hR : 0 ≤ R) (hy : 0 ≤ y)
    (hD : D^(κ/2) ≤ W^2) (hsmall : W*R ≤ y/2)
    (hL : 8*L*y^b ≤ 1/P^4) (p f d : ℤ → ℝ)
    (hp : ∀ i ∈ Ioc (-(L:ℤ)) L, 0 ≤ d i ∧ d i ≤ D ∧
      p i ≤ d i^(κ*b/2)+(W^2)^b)
    (hf : ∀ i ∈ Ioc (-(L:ℤ)) L, f i ≤ 2*Real.sqrt (p i)*R^b) :
    (∑ i ∈ Ioc (-(L:ℤ)) L, f i) ≤ 1/P^4/(2:ℝ)^b := by
  have hh (i : ℤ) (hi : i ∈ Ioc (-(L:ℤ)) L) : f i ≤ 4*(y/2)^b := by
    obtain ⟨hd,hmax,hu⟩ := hp i hi
    rw [show κ*b/2 = κ/2*b by ring,Real.rpow_mul_natCast hd] at hu
    have he := pow_le_pow_left₀ (Real.rpow_nonneg hd (κ/2))
      ((Real.rpow_le_rpow hd hmax (by positivity : 0 ≤ κ/2)).trans hD) b
    have hz : Real.sqrt (p i) ≤ 2*W^b := by
      apply (Real.sqrt_le_iff).mpr
      rw [pow_right_comm W 2 b] at hu he
      exact ⟨by positivity,by linarith [sq_nonneg (W^b)]⟩
    refine (hf i hi).trans ?_
    calc
      _ ≤ 2*(2*W^b)*R^b := by gcongr
      _ = 4*(W*R)^b := by rw [mul_pow];ring
      _ ≤ _ := by gcongr
  have hcard : ((Ioc (-(L:ℤ)) L).card:ℝ) = 2*L := by
    have h := Int.card_Ioc_of_le _ _ (show -(L:ℤ) ≤ L by omega)
    have h' : ((Ioc (-(L:ℤ)) L).card:ℤ) = 2*(L:ℤ) := by omega
    exact_mod_cast h'
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,hcard,div_pow]
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hL (by positivity : 0 ≤ (2:ℝ)^b))

end Window.Pairs

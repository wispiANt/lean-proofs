module

public import Joined.NodeGeometricSum

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_small_rank_sum (L : ℕ) (P S A B E T : ℝ) (hP : 0 < P) (hS : 0 < S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (p f : ℤ → ℝ)
    (hp : ∀ i ∈ Ioc (-(L:ℤ)) L, 0 ≤ p i ∧
      p i ≤ A*Real.exp (-|(i:ℝ)|/P) + B*Real.exp (-|(i:ℝ)|/S) + E)
    (hf : ∀ i ∈ Ioc (-(L:ℤ)) L, f i ≤ p i+Real.sqrt (p i)*Real.sqrt T) :
    (∑ i ∈ Ioc (-(L:ℤ)) L, f i) ≤
      2*(A*(2*P+1)+B*(2*S+1)) + 2*L*(2*E+T) := by
  let R := Ioc (-(L:ℤ)) L
  have hh (i : ℤ) (hi : i ∈ R) : f i ≤
      2*(A*Real.exp (-|(i:ℝ)|/P) + B*Real.exp (-|(i:ℝ)|/S)) + (2*E+T) := by
    obtain ⟨hn,hu⟩ := hp i hi
    nlinarith only [hf i hi,hu,hn,hT,Real.sq_sqrt hn,Real.sq_sqrt hT,
      sq_nonneg (Real.sqrt (p i)-Real.sqrt T)]
  have hcard : (R.card:ℝ) = 2*L := by
    have h := Int.card_Ioc_of_le _ _ (show -(L:ℤ) ≤ L by omega)
    have h' : (R.card:ℤ) = 2*(L:ℤ) := by unfold R;omega
    exact_mod_cast h'
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,hcard]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (node_geometric_sum L P hP) hA)
    (mul_le_mul_of_nonneg_left (node_geometric_sum L S hS) hB)) (by norm_num)) le_rfl

end Window.Pairs

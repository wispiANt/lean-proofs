module

public import Joined.NodeCyclicFull
public import Joined.NodeRootMean

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_designation_data {n r a b : ℕ} (w c : Fin n → ℝ) (β C D S α η : ℝ)
    (hn : 0 < n) (hsize : 2*(a+b) ≤ n) (hw : ∀ x, β ≤ w x)
    (hc : ∀ x, |c x| ≤ C) (hzero : ∑ x, c x = 0) (hss : ∑ x, c x^2 ≤ r*S^2)
    (hd : 0 ≤ D) (hs : 0 < S) (ha : 0 ≤ α) (hp : ((a:ℝ)+b)/n ≤ D*α)
    (hη : (a:ℝ)/n ≤ η)
    (hτ : η^2*(∑ x, (w x-1)^2) ≤ r*(D*(α*S+1/S))^2) :
    DesignationData univ a b w c β C D r S α := by
  unfold DesignationData
  rw [card_univ,Fintype.card_fin]
  refine ⟨hn,hsize,fun x _ => hw x,hzero,fun x _ => hc x,hss,hp,?_⟩
  have hη' : 0 ≤ η := le_trans (by positivity) hη
  refine (mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact hτ.trans (le_of_eq (by ring))

end Window.Pairs

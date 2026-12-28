module

public import Joined.Tree.CurvatureChainScore

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The actual two-part score energy gives the common drift
constant used in the two directions of a short rank chain. -/
theorem curvature_step_scale (M K P A S T k l : ℝ)
    (hM : 0 ≤ M) (hK : 0 < K) (hP : 0 < P)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 ≤ A) (hE : S+T ≤ A*M^2/K)
    (hk : K/2 ≤ k) (hl : K/2 ≤ l) :
    (Real.sqrt (S/k)+Real.sqrt (T/l))/P ≤ (2*Real.sqrt (2*A))*M/(K*P) ∧
      2*(S+T)/P^2 ≤ 2*A*M^2/(K*P^2) := by
  have hhalf : 0 < K/2 := by positivity
  have he (x t : ℝ) (hx : 0 ≤ x) (hx' : x ≤ A*M^2/K) (ht : K/2 ≤ t) :
      Real.sqrt (x/t) ≤ Real.sqrt (2*A)*M/K := by
    have hq := (div_le_div_of_nonneg_left hx hhalf ht).trans
      (div_le_div_of_nonneg_right hx' hhalf.le)
    have hs' := Real.sqrt_le_sqrt hq
    have hsq : A*M^2/K/(K/2) = (Real.sqrt (2*A)*M/K)^2 := by
      rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*A)]
      field_simp
      <;> ring
    rw [hsq,Real.sqrt_sq (by positivity)] at hs'
    exact hs'
  constructor
  · have hh := add_le_add (he S k hS ((le_add_of_nonneg_right hT).trans hE) hk)
      (he T l hT ((le_add_of_nonneg_left hS).trans hE) hl)
    exact (div_le_div_of_nonneg_right hh hP.le).trans_eq (by ring)
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) (sq_nonneg P)).trans_eq
      (by simp only [div_mul_eq_div_div]; ring)

end WindowTree

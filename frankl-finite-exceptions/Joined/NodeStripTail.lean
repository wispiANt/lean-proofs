module

public import Joined.NodePoolChernoff

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_strip_tail {m N k l : ℕ} (hk : k ≤ m) (hl : l ≤ N)
    (c : Fin m → ℝ) (d : Fin N → ℝ) (C P i s : ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (hC : ∀ x, |c x| ≤ C) (hD : ∀ x, |d x| ≤ C) (hs : |s*i| * C ≤ 1)
    (hs' : 0 ≤ s) (hi : 10*P ≤ |i|)
    (hV : s*((k:ℝ)/m*(∑ x, c x^2) + (l:ℝ)/N*(∑ x, d x^2)) ≤ 1/4)
    (H : Finset (RowPair m N))
    (he : ∀ X ∈ H, |(∑ x ∈ X.1, c x)+(∑ x ∈ X.2, d x)-i| ≤ 5*P) :
    density (productSlice m N k l) (· ∈ H) ≤ Real.exp (-s*i^2/4) := by
  refine (node_pool_chernoff hk hl c d C (s*i) (s*(i^2/2)) hc hd hC hD hs H ?_).trans ?_
  swap
  · apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hV (mul_nonneg hs' (sq_nonneg i))]
  intro X _ hx
  let x := (∑ x ∈ X.1, c x)+(∑ x ∈ X.2, d x)
  have h : |x-i| ≤ |i|/2 := (he X hx).trans (by linarith)
  have ha := neg_le_abs (i*(x-i))
  rw [abs_mul] at ha
  have hh := ha.trans (mul_le_mul_of_nonneg_left h (abs_nonneg i))
  rw [← mul_div_assoc,← sq,sq_abs] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by change i^2/2 ≤ i*x;linarith) hs'

end Window.Pairs

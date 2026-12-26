module

public import KKT

public section

/-!
# Kato–Kosuda–Tokushige, Extending Muirhead's inequality, Conjecture 2

The outer sum is (7), with the elementary symmetric functions in (6)
written as sums over subsets of each size. The right product is (8).
-/

open Finset

/-- For every arity at least three and arbitrary nonnegative real inputs,
the polynomial difference is nonnegative and vanishes exactly on the diagonal. -/
theorem kato_kosuda_tokushige (r : ℕ) (hr : 3 ≤ r)
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let a := ∏ i, x i
    let s := fun i => ∑ k ∈ range (r-1), x i ^ (k+1)
    let e := fun j => ∑ t ∈ powersetCard j univ, ∏ i ∈ t, s i
    let f := fun k => ∑ j ∈ range (k+1), e j
    let F := ∑ j ∈ range (r-1), a ^ j * f (r-2-j)
    let G := ∏ i, ∑ k ∈ range (r-1), x i ^ k
    0 ≤ F - G ∧ (F - G = 0 ↔ ∀ i j, x i = x j) := by
  cases r with
  | zero => omega
  | succ m =>
    simpa only [KKT.F, KKT.B, KKT.f_eq_sum, KKT.s_eq_sum, KKT.P, Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
      using! KKT.conjecture2 m (by omega) x hx

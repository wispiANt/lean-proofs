module

public import Joined.FirstStopSampleMoment
public import Joined.HiddenLevelDecomposition
public import Joined.SliceMatchingDirichlet
public import Joined.UniformPrefix

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Viewing a finite slice as a type preserves its uniform mean. -/
theorem slice_point_expectation {n k : ℕ} (F : Row n → ℝ) :
    (𝔼 X : SlicePoint n k, F X.val) = 𝔼 X ∈ slice n k, F X := by
  classical
  let A := slice n k
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  change (∑ X : A, F X.val)/((univ : Finset A).card : ℝ) = _
  rw [show (univ : Finset A) = A.attach by ext X; simp,card_attach,sum_attach A F]

/-- Product slice means can also be written as iterated
expectations on the two families of rows. -/
theorem slice_point_product_expectation {n m k l : ℕ} (F : Row n → Row m → ℝ) :
    (𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l, F U.val V.val) =
      𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, F U V := by
  have h (U : SlicePoint n k) := slice_point_expectation (k := l) (F U.val)
  simp only [h]
  exact slice_point_expectation (k := k) (fun U => 𝔼 V ∈ slice m l, F U V)

/-- Projecting the two independent orders gives the product of
the two finite slice means. -/
theorem rounding_product_prefix_expectation {n m k l : ℕ} (hk : k ≤ n) (hl : l ≤ m)
    (F : Row n → Row m → ℝ) :
    (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m),
      F (orderedPrefix p k) (orderedPrefix q l)) =
    𝔼 U : SlicePoint n k, 𝔼 V : SlicePoint m l, F U.val V.val := by
  have hQ (p : Equiv.Perm (Fin n)) :
      (𝔼 q : Equiv.Perm (Fin m), F (orderedPrefix p k) (orderedPrefix q l)) =
        𝔼 V ∈ slice m l, F (orderedPrefix p k) V :=
    uniform_order_prefix hl _
  simp only [hQ,slice_point_expectation]
  rw [slice_point_expectation (fun U => 𝔼 V ∈ slice m l, F U V)]
  exact uniform_order_prefix hk (fun U => 𝔼 V ∈ slice m l, F U V)

/-- The product measure on finite uniform slices supports the usual
square-root triangle inequality for a finite sum. -/
theorem rounding_slice_product_norm_sum {n m k l : ℕ} {J : Type*} [Fintype J]
    (F : J → Row n → Row m → ℝ) :
    Real.sqrt (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (∑ j, F j U V)^2) ≤
      ∑ j, Real.sqrt (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F j U V)^2) := by
  classical
  have H := sqrt_expect_square_sum ((slice n k) ×ˢ (slice m l)) (univ : Finset J)
    (fun j x => F j x.1 x.2)
  simpa only [expect_product] using H

end WindowRanks

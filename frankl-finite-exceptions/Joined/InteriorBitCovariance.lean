module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

noncomputable def centeringKernel {A : Type*} [Fintype A] [DecidableEq A]
    (u v : A) : ℝ := (if u = v then 1 else 0) - 1/(Fintype.card A : ℝ)

theorem centering_kernel_symmetric {A : Type*} [Fintype A] [DecidableEq A] (u v : A) :
    centeringKernel u v = centeringKernel v u := by simp [centeringKernel,eq_comm]

theorem centering_kernel_idempotent {A : Type*} [Fintype A] [DecidableEq A] (u v : A) :
    (∑ w, centeringKernel u w * centeringKernel w v) = centeringKernel u v := by
  let d : ℝ := 1/(Fintype.card A : ℝ)
  have : Nonempty A := ⟨u⟩
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have he (w : A) : centeringKernel u w * centeringKernel w v =
      (if u = w then (if w = v then 1 else 0) else 0) -
      (if u = w then d else 0) - (if w = v then d else 0) + d^2 := by
    unfold centeringKernel
    split_ifs <;> simp only [d] <;> ring
  simp_rw [he]
  simp only [sum_add_distrib,sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',
    mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,centeringKernel]
  unfold d
  field_simp
  ring

/-- The Gram matrix of centered inclusion bits on a slice is the scalar
variance coefficient times the projection off the constant coefficients. -/
theorem centered_bit_covariance {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ}
    (hk : k ≤ I.card) (hI : 1 < I.card) (u v : I) :
    let p : ℝ := (k : ℝ)/I.card
    smean I k (fun X => ((if u.val ∈ X then 1 else 0)-p) *
      ((if v.val ∈ X then 1 else 0)-p)) =
      ((k : ℝ) * (I.card-k) / ((I.card : ℝ)*(I.card-1))) * centeringKernel u v := by
  let p : ℝ := (k : ℝ)/I.card
  let f (a : α) (X : Finset α) : ℝ := if a ∈ X then 1 else 0
  have hI₁ : (1 : ℝ) < I.card := by exact_mod_cast hI
  have hI₀ : (I.card : ℝ) ≠ 0 := by linarith
  have hI' : (I.card : ℝ)-1 ≠ 0 := by linarith
  have he (X : Finset α) : (f u X-p)*(f v X-p) =
      f u X*f v X - p*f u X - p*f v X + p^2 := by ring
  change smean I k (fun X => (f u X-p)*(f v X-p)) = _
  simp_rw [he]
  rw [smean_add,smean_sub,smean_sub,smean_mul_left,smean_mul_left,smean_const hk]
  have hfu : smean I k (f u) = p := smean_mem hk u.property
  have hfv : smean I k (f v) = p := smean_mem hk v.property
  rw [hfu,hfv]
  by_cases huv : u = v
  · subst v
    have hprod : smean I k (fun X => f u X * f u X) = p := by
      rw [← hfu]
      exact smean_congr fun X _ _ => by unfold f; split_ifs <;> norm_num
    rw [hprod]
    simp only [centeringKernel,Fintype.card_coe,ite_true]
    unfold p
    field_simp
    ring
  · have huv' : u.val ≠ v.val := fun h => huv (Subtype.ext h)
    rw [show smean I k (fun X => f u X * f v X) =
      (k : ℝ)*(k-1)/((I.card:ℝ)*(I.card-1)) from smean_mem_mem hk u.property v.property huv']
    simp only [centeringKernel,ite_eq_right huv,Fintype.card_coe]
    unfold p
    field_simp
    ring

end WindowSlices

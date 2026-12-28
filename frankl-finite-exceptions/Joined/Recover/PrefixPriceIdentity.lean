module

public import Joined.Recover.LocalWidths

@[expose] public section

open Finset

namespace Window.Recover

/-- Prefix differences are signed sums of the label scores across the
interval separating the two cuts. -/
theorem priced_prefix_difference (a : Parameters) (X : Row a.n) {M v : ℕ}
    (hM : M ≤ a.n) (hv : v ≤ a.n) :
    centeredAtWidth a X v-centeredAtWidth a X M =
      (∑ x : Fin a.n, if M ≤ x.val ∧ x.val < v then
        ((if x ∈ X then 1 else 0 : ℝ)-1/a.r) else 0) -
      ∑ x : Fin a.n, if v ≤ x.val ∧ x.val < M then
        ((if x ∈ X then 1 else 0 : ℝ)-1/a.r) else 0 := by
  classical
  let f (x : Fin a.n) : ℝ := (if x ∈ X then 1 else 0)-1/a.r
  have h (j : ℕ) (hj : j ≤ a.n) :
      (∑ x : Fin a.n, if x.val < j then f x else 0) =
        (prefixCount j X : ℝ)-(j : ℝ)/a.r := by
    rw [← sum_filter]
    change (∑ x ∈ initialSegment a.n j, f x) = _
    unfold f
    rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,card_initialSegment hj]
    have he : (initialSegment a.n j).filter (· ∈ X) = X ∩ initialSegment a.n j := by
      ext x
      simp only [mem_filter,mem_inter,and_comm]
    rw [he,prefixCount]
    ring
  have ee (i : Fin a.n) :
      (if i.val < v then f i else 0)-(if i.val < M then f i else 0) =
        (if M ≤ i.val ∧ i.val < v then f i else 0) -
          (if v ≤ i.val ∧ i.val < M then f i else 0) := by
    by_cases h₁ : i.val < v <;> by_cases h₂ : i.val < M <;>
      simp [h₁,h₂]
    rw [if_neg (not_le.mpr h₂), if_neg (not_le.mpr h₁),sub_zero]
  change _ = (∑ x : Fin a.n, if M ≤ x.val ∧ x.val < v then f x else 0) -
    ∑ x : Fin a.n, if v ≤ x.val ∧ x.val < M then f x else 0
  rw [← sum_sub_distrib]
  simp_rw [← ee]
  rw [sum_sub_distrib,h _ hv,h _ hM,centeredAtWidth,centeredAtWidth]
  ring

set_option maxHeartbeats 900000 in
/-- Equality (10.8) in the finite prefix convention. Labels between the
cut and a grid point receive its price with the sign of the displacement. -/
theorem prefix_price_identity (a : Parameters) (X : Row a.n) (M : ℕ) (hM : M ≤ a.n)
    (G : Finset ℕ) (hG : ∀ j ∈ G, j ≤ a.n) (p : G → ℝ) (hP : ∑ j, p j=1) :
    (∑ j : G, p j*centeredAtWidth a X j.val)-centeredAtWidth a X M =
      (∑ x : Fin a.n, if M ≤ x.val then
        ((∑ j : G, if x.val < j.val then p j else 0)*((if x ∈ X then 1 else 0 : ℝ)-1/a.r)) else 0) -
      ∑ x : Fin a.n, if x.val < M then
        ((∑ j : G, if j.val ≤ x.val then p j else 0)*((if x ∈ X then 1 else 0 : ℝ)-1/a.r)) else 0 := by
  classical
  let f (x : Fin a.n) : ℝ := (if x ∈ X then 1 else 0)-1/a.r
  have hh : (∑ j : G, p j*centeredAtWidth a X j.val)-centeredAtWidth a X M =
      ∑ j : G, p j*(centeredAtWidth a X j.val-centeredAtWidth a X M) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,hP,one_mul]
  rw [hh]
  simp_rw [fun j : G => priced_prefix_difference a X hM (hG j j.2),mul_sub,mul_sum]
  rw [sum_sub_distrib,sum_comm,sum_comm (s := (univ : Finset G))]
  congr 1 <;> apply sum_congr rfl <;> intro x _
  · by_cases hm : M ≤ x.val
    · simp only [hm,true_and,ite_true]
      rw [← mul_sub]
      change (∑ j : G, p j*(if x.val < j.val then f x else 0)) =
        (∑ j : G, if x.val < j.val then p j else 0)*f x
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      by_cases hv : x.val < j.val <;> simp [hv]
    · simp [hm]
  · by_cases hm : x.val < M
    · simp only [hm,and_true,ite_true]
      rw [← mul_sub]
      change (∑ j : G, p j*(if j.val ≤ x.val then f x else 0)) =
        (∑ j : G, if j.val ≤ x.val then p j else 0)*f x
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      by_cases hv : j.val ≤ x.val <;> simp [hv]
    · simp [hm]

end Window.Recover

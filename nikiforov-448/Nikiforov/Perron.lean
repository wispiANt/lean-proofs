module

public import Nikiforov.Fourth

public section
open Matrix Finset
namespace Nikiforov.Balanced
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ)

theorem ortho (i j : ι) : ∑ a, vec z i a * vec z j a = if i = j then 1 else 0 := by
  let U := (symmetric z).eigenvectorUnitary
  have he := congrArg (fun A : Matrix ι ι ℝ => A i j) (Unitary.coe_star_mul_self U)
  simpa [Matrix.mul_apply, Matrix.one_apply, U, vec] using he

variable (hz : ∀ i, 0 ≤ z i)
include hz

theorem trace_zero : ∑ i, lam z i = 0 := by
  have h := (symmetric z).trace_eq_sum_eigenvalues
  have ht : trace (reduced z) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [reduced, vecMulVec_apply, ← pow_two, Real.sq_sqrt (hz i)]
  rw [ht] at h
  simpa [lam] using h.symm

theorem second_moment :
    ∑ i, lam z i ^ 2 = (∑ i, z i)^2 - ∑ i, z i^2 := by
  calc
    _ = ∑ a, (reduced z ^ 2) a a := by
      simp_rw [power_entry]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp_rw [show ∀ x y : ℝ, x*y*x = y*(x*x) by intros; ring, ← mul_sum]
      simp [ortho]
    _ = _ := by
      simp_rw [square_diag z hz, mul_sub, sum_sub_distrib, ← sum_mul, sq]

theorem overlap_ne {i : ι} (hi : 0 < lam z i) : overlap z i ≠ 0 := by
  intro h
  have he (a : ι) : vec z i a = 0 := by
    have H := coordinate z i a
    rw [h, mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (add_pos_of_pos_of_nonneg hi (hz a)).ne'
  have H := ortho z i i
  simp [he] at H

theorem unique_pos {i j : ι} (hi : 0 < lam z i) (hj : 0 < lam z j) : i = j := by
  by_contra h
  have hzero := ortho z i j
  rw [ite_eq_right h] at hzero
  have aux (a : ι) :
      vec z i a * vec z j a =
      z a / ((lam z i+z a)*(lam z j+z a)) * (overlap z i*overlap z j) := by
    have hi' := add_pos_of_pos_of_nonneg hi (hz a)
    have hj' := add_pos_of_pos_of_nonneg hj (hz a)
    rw [(eq_div_iff hi'.ne').mpr ((mul_comm _ _).trans (coordinate z i a)),
      (eq_div_iff hj'.ne').mpr ((mul_comm _ _).trans (coordinate z j a))]
    field_simp
    rw [Real.sq_sqrt (hz a)]
    ring
  simp_rw [aux, ← sum_mul] at hzero
  have hn := mul_ne_zero (overlap_ne z hz hi) (overlap_ne z hz hj)
  have hall := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    div_nonneg (hz a) (mul_pos (add_pos_of_pos_of_nonneg hi (hz a))
      (add_pos_of_pos_of_nonneg hj (hz a))).le)).mp ((mul_eq_zero.mp hzero).resolve_right hn)
  have he (a : ι) : z a = 0 := by
    have hd := mul_pos (add_pos_of_pos_of_nonneg hi (hz a)) (add_pos_of_pos_of_nonneg hj (hz a))
    exact (div_eq_zero_iff.mp (hall a (mem_univ _))).resolve_right hd.ne'
  apply overlap_ne z hz hi
  simp [overlap, dotProduct, he]

theorem pos_exists {a : ι} (ha : 0 < z a) {b : ι} (hb : z a < z b) :
    ∃ i, 0 < lam z i := by
  by_contra! h
  have hall := (sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp (trace_zero z hz)
  have H := weight_sum z hz b a ha hb
  simp [fun i => hall i (mem_univ _), weight] at H

theorem abs_le {i : ι} (hi : 0 < lam z i) (j : ι) : |lam z j| ≤ lam z i := by
  by_cases h : i = j
  · subst j; exact (abs_of_pos hi).le
  have hn (k : ι) (hk : k ∈ univ.erase i) : lam z k ≤ 0 :=
    le_of_not_gt fun hp => (mem_erase.mp hk).1 (unique_pos z hz hp hi)
  have hsum := (sum_erase_add _ (lam z) (mem_univ i)).trans (trace_zero z hz)
  have hm : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
  have hr := sum_nonpos (s := (univ.erase i).erase j) (f := lam z)
    (fun k hk => hn k (mem_erase.mp hk).2)
  rw [abs_of_nonpos (hn j hm)]
  linarith [sum_erase_add _ (lam z) hm]

end Nikiforov.Balanced

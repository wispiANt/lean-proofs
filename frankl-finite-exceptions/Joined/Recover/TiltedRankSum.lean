module

public import Joined.Recover.LocalNegativeRanks

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- An exponential sum over any finite set of integer offsets to the left
of a real cutoff. This keeps the full geometric denominator. -/
theorem exponential_rank_sum (I : Finset ℤ) {L x : ℝ} (hL : 0 < L)
    (hx : ∀ j ∈ I, (j : ℝ) ≤ x) :
    ∑ j ∈ I, Real.exp (L*j) ≤ Real.exp (L*x)/(1-Real.exp (-L)) := by
  classical
  let q := Real.exp (-L)
  let J := ⌊x⌋
  let t (j : ℤ) := (J-j).toNat
  have ht (j : ℤ) (hj : j ∈ I) : (t j : ℤ) = J-j := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (Int.le_floor.mpr (hx j hj)))
  have hBig (j : ℤ) (hj : j ∈ I) : Real.exp (L*j) = Real.exp (L*(J : ℝ))*q^(t j) := by
    unfold q
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    have h := congrArg (fun z : ℤ => (z : ℝ)) (ht j hj)
    push_cast at h
    nlinarith only [congrArg (fun w : ℝ => L*w) h]
  have hJ : (J : ℝ) ≤ x := Int.floor_le x
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL)
  have hqp : 0 ≤ q := (Real.exp_pos _).le
  have hInj : Set.InjOn t I := by
    intro j hj k hk he
    have hh := congrArg (fun z : ℕ => (z : ℤ)) he
    rw [ht j hj,ht k hk] at hh
    omega
  have hs : ∑ j ∈ I, q^(t j) ≤ 1/(1-q) := by
    rw [← sum_image hInj]
    let N := (I.image t).sup id+1
    have hsub : I.image t ⊆ range N := by
      intro j hj
      have h := le_sup (f := id) hj
      exact mem_range.mpr (Nat.lt_succ_of_le h)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg hqp i)).trans
      (by simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hqp hq))
  calc
    _ = Real.exp (L*(J : ℝ))*∑ j ∈ I, q^(t j) := by
      rw [mul_sum]
      exact sum_congr rfl hBig
    _ ≤ Real.exp (L*x)*(1/(1-q)) := by
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ hL.le))
        hs (sum_nonneg fun _ _ => pow_nonneg hqp _) (Real.exp_pos _).le
    _ = _ := by unfold q; ring

/-- The averaging step of the tilted-rank count, with an arbitrary finite
test law for the fluctuation at rank zero. -/
theorem tilted_rank_threshold_bound {Ω : Type*} (S : Finset Ω) (Y : Ω → ℝ)
    (I : Finset ℤ) {L t : ℝ} (hL : 0 < L) :
    (∑ j ∈ I, Real.exp (L*j)*density S (fun X => (j : ℝ)+Y X ≤ t)) ≤
      Real.exp (L*t)/(1-Real.exp (-L))*expectation S (fun X => Real.exp (-L*Y X)) := by
  classical
  have he : (∑ j ∈ I, Real.exp (L*j)*density S (fun X => (j : ℝ)+Y X ≤ t)) =
      (∑ X ∈ S, ∑ j ∈ I.filter (fun j : ℤ => (j : ℝ) ≤ t-Y X), Real.exp (L*j))/(S.card : ℝ) := by
    calc
      _ = (∑ j ∈ I, ∑ X ∈ S,
        if (j : ℝ) ≤ t-Y X then Real.exp (L*j) else 0)/(S.card : ℝ) := by
        rw [sum_div]
        apply sum_congr rfl
        intro j _
        rw [density, ← mul_div_assoc, ← sum_filter, sum_const, nsmul_eq_mul]
        have hP (X : Ω) : (j : ℝ)+Y X ≤ t ↔ (j : ℝ) ≤ t-Y X := le_sub_iff_add_le.symm
        have hEq : S.filter (fun X => (j : ℝ)+Y X ≤ t) =
            S.filter (fun X => (j : ℝ) ≤ t-Y X) := by
          ext X
          simp only [mem_filter,hP]
        rw [hEq,mul_comm]
      _ = _ := by rw [sum_comm]; simp_rw [← sum_filter]
  rw [he]
  unfold expectation
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro X _
  have hh := exponential_rank_sum (I.filter fun j : ℤ => (j : ℝ) ≤ t-Y X) hL
    (fun _ hj => (mem_filter.mp hj).2)
  refine hh.trans_eq ?_
  rw [mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

end Window.Recover

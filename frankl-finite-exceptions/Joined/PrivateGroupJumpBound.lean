module

public import Joined.GroupMergerJump
public import Joined.OverlapStatement
public import Joined.PrivateGroupIdentity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem private_group_survival_unit {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (i : ℤ) :
    groupSurvival (privateGroupTests f) i ∈ Set.Icc 0 1 := by
  classical
  unfold groupSurvival groupMean Window.expectation
  rw [← expect_eq_sum_div_card]
  let D := privateGroupTests f
  have hn (o : FullPartOrders b) (u : Fin f.count) :
      (if i ≤ D.stop o 0 0 u then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := by
    split_ifs <;> constructor <;> norm_num
  refine ⟨expect_nonneg (fun o _ => sum_nonneg (fun u _ =>
    mul_nonneg (hf.1 u) (hn o u).1)),?_⟩
  refine (expect_le_expect (fun o _ => ?_)).trans_eq (expect_const univ_nonempty 1)
  calc
    _ ≤ ∑ u, f.weight u*1 := sum_le_sum (fun u _ =>
      mul_le_mul_of_nonneg_left (hn o u).2 (hf.1 u))
    _ = 1 := by simp only [mul_one,hf.2.1]

/-- On the actual one-row clip, the signed merger jump costs O(1/K)
uniformly in both ranks, by the proved one-overlap operator. -/
theorem private_group_jump_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L), f.Valid → b.m ≤ a.n →
      6*(M+1) ≤ b.K → 6*(M+1) ≤ b.g →
      9*b.K ≤ b.m → 9*b.g ≤ b.N → K₀ ≤ b.K →
      ∀ i ∈ Icc (-(M : ℤ)) (M : ℤ), ∀ j ∈ Icc (-(M : ℤ)) (M : ℤ),
      |groupJoint (privateGroupTests f) (privateGroupTests f) false i j-
        groupJoint (privateGroupTests f) (privateGroupTests f) true i j| ≤ C/b.K := by
  obtain ⟨K₀,p,C,_,hC,H⟩ := WindowSlices.overlap_operator_target
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀ i hi j hj
  let D := privateGroupTests f
  have hLo : D.low = -(M : ℤ) := by simp [GroupRankTests.low]
  have hHi : D.high = (M : ℤ) := by simp [GroupRankTests.high]
  have hI' : i ∈ Icc D.low D.high := by simpa only [hLo,hHi] using hi
  have hJ' : j ∈ Icc D.low D.high := by simpa only [hLo,hHi] using hj
  by_cases hBottom : i = D.low
  · have hEq : groupJoint D D false i j = groupJoint D D true i j := by
      have hStart : (if true && decide (D.low < i) then i-1 else i) = i := by
        rw [hBottom]
        simp
      unfold groupJoint
      apply congrArg (expectation univ)
      funext o
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      try dsimp only
      rw [hStart]
      try rfl
    rw [show privateGroupTests f = D from rfl,hEq,sub_self,abs_zero]
    positivity
  have hI : i > D.low := lt_of_le_of_ne (mem_Icc.mp hI').1 (Ne.symm hBottom)
  let k (i : ℤ) := startInside b 1 i
  let l (i : ℤ) := startOutside b 1 i
  let n := ((univ : Row a.n) ∩ initialSegment a.n b.m).card
  let m := ((univ : Row a.n) \ initialSegment a.n b.m).card
  have hn : n = b.m := by dsimp only [n]; rw [univ_inter,card_initialSegment hm]
  have hm' : m = b.N := by
    dsimp only [m]
    rw [← compl_eq_univ_sdiff,card_compl,Fintype.card_fin,card_initialSegment hm]
    rfl
  have hSmall (q : ℤ) (hq : q ∈ Icc (-(M : ℤ)) (M : ℤ)) :
      b.K-M ≤ k q ∧ k q ≤ b.K+M ∧ l q ≤ b.g+M := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
    simp only [k,l,startInside,startOutside,Nat.one_mul]
    exact ⟨by omega,by omega,by omega⟩
  have hiK := hSmall i hi
  have hjK := hSmall j hj
  have h₀ : 0 < ((1*b.K : ℕ) : ℤ)+i := by have := (mem_Icc.mp hi).1; omega
  have h₁ : 0 ≤ ((1*b.g : ℕ) : ℤ)-i := by have := (mem_Icc.mp hi).2; omega
  have hpI : 0 < k i := by omega
  have hpJ : 0 < k j := by omega
  have hSum : b.K ≤ k i+k j := by omega
  have hnRoom : k i+k j ≤ n := by omega
  have hmRoom : l i+1+l j ≤ m := by omega
  have hNest (o : FullPartOrders b) (u : Fin D.count) (x y : ℤ)
      (hx : D.low ≤ x) (hxy : x ≤ y) (hy : y ≤ D.high)
      (hp : D.pass u y (D.row o 0 0 y)) : D.pass u x (D.row o 0 0 x) :=
    private_group_pass_nested f hf hm o u 0 0 (by omega) (by omega)
      x y (hLo ▸ hx) hxy (hHi ▸ hy) hp
  let A := C/((k i : ℝ)+k j)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hOp := (H n (k i) (k j) hpI hpJ (by omega) (by omega) (by omega)
    (hK₀.trans hSum) 2 (by simp)).1
  have h := group_merger_jump_l2 D D i j (private_group_tests_valid f hf)
    (private_group_tests_valid f hf) hI' hJ' hI h₀ h₁ hpJ hnRoom hmRoom hNest hNest A hA hOp
  have hS (q : ℤ) : Real.sqrt (groupSurvival D q*(1-groupSurvival D q)) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    have hq := private_group_survival_unit f hf q
    exact ⟨by norm_num,by nlinarith only [hq.1,hq.2,sq_nonneg (groupSurvival D q)]⟩
  refine h.trans ?_
  calc
    _ ≤ A := by
      apply mul_le_of_le_one_right hA
      exact (mul_le_mul (hS i) (hS j) (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num)
    _ ≤ C/b.K := by
      dsimp only [A]
      apply div_le_div_of_nonneg_left hC.le (by exact_mod_cast (show 0 < b.K by omega))
      exact_mod_cast hSum

end WindowRanks

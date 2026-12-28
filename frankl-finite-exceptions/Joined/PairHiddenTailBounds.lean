module

public import Joined.AggregatePrivateSecondMoment
public import Joined.PairRankProbabilityTails
public import Joined.RankFieldMarginal

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem probability_indicator_nonneg (p : Prop) [Decidable p] :
    0 ≤ (if p then (1 : ℝ) else 0) := by split_ifs <;> norm_num

open Classical in
theorem pair_containing_hidden_rows {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ)
    (hk : 0 ≤ 2*(b.K : ℤ)+z)
    (hs : (2*(b.K : ℤ)+z).toNat+(2*(b.g : ℤ)-z).toNat = a.d+a.d) :
    (pairContainingField f z).rows b = aggregateRank b z := by
  ext X
  simp only [HiddenField.rows,aggregateRank,pairContainingField,hs,mem_filter]
  have hCast : (((2*(b.K : ℤ)+z).toNat : ℕ) : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg hk
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨h,by exact (congrArg (fun n : ℕ => (n : ℤ)) hz).trans hCast⟩
  · rintro ⟨h,hz⟩
    exact ⟨h,by exact_mod_cast hz.trans hCast.symm⟩

open Classical in
/-- A rank test on an avoiding set has its linear deviation bounded
by the private cutoff's absolute moment tail. -/
theorem pair_avoiding_hidden_tail {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (z : ℤ)
    (hz : -(M : ℤ) ≤ z) (hz₀ : z ≠ 0)
    (hK : ((b.K : ℤ)+z).toNat ≤ b.m) (hg : ((b.g : ℤ)-z).toNat ≤ b.N) :
    (𝔼 X ∈ (pairAvoidingField f z).rows b, |private_rank_mean f z X-(if z ≤ 0 then 1 else 0)|) ≤
      f.average (fun o u => |(f.cutoff o u : ℝ)|^12)/|(z : ℝ)|^12 := by
  rw [pair_avoiding_linear_deviation f hf hm z hz hK hg]
  have hZ : 0 < |(z : ℝ)| := abs_pos.mpr (by exact_mod_cast hz₀)
  refine (le_trans ?_ (private_cutoff_markov_twelve f hf _ hZ))
  unfold PrivateRankTests.average Window.expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro o _
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (hf.1 u)
  dsimp only
  let t := f.cutoff o u
  by_cases hs : z > 0
  · simp only [if_pos hs]
    by_cases h : z ≤ t
    · have h' : (z : ℝ) ≤ (t : ℝ) := by exact_mod_cast h
      have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hs.le
      have hA : (z : ℝ) ≤ |(f.cutoff o u : ℝ)| := h'.trans (le_abs_self _)
      simp only [show z ≤ f.cutoff o u from h,if_true,abs_of_nonneg hz',if_pos hA,le_refl]
    · simp only [show ¬ z ≤ f.cutoff o u from h,if_false]
      exact (by split_ifs <;> norm_num)
  · simp only [if_neg hs]
    by_cases h : t < z
    · have h' : (t : ℝ) < (z : ℝ) := by exact_mod_cast h
      have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hs
      have H : |(z : ℝ)| ≤ |(t : ℝ)| := by
        rw [abs_of_nonpos hz',abs_of_nonpos (h'.le.trans hz')]
        linarith
      change |(z : ℝ)| ≤ |(f.cutoff o u : ℝ)| at H
      simp only [show f.cutoff o u < z from h,if_true,if_pos H,le_refl]
    · simp only [show ¬ f.cutoff o u < z from h,if_false]
      exact (by split_ifs <;> norm_num)

open Classical in
/-- An aggregate hidden test has the same moment envelope. When the
rank exceeds the feasible upper clip, its test is identically zero
and its lower tail is already forced by the original cutoff. -/
theorem pair_containing_hidden_tail {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hM : 2*(b.K+M) ≤ b.m) (hN : 2*(b.g+M) ≤ b.N)
    (z : ℤ) (hz : -(2*(M : ℤ)) ≤ z)
    (hzLarge : 4 ≤ |z|) (hK : 0 ≤ 2*(b.K : ℤ)+z)
    (hsize : (2*(b.K : ℤ)+z).toNat+(2*(b.g : ℤ)-z).toNat = a.d+a.d) :
    (𝔼 X ∈ (pairContainingField f z).rows b,
      |aggregateTrialPass f z X-(if z ≤ 0 then 1 else 0)|) ≤
      2*(f.average (fun o u => |(f.cutoff o u : ℝ)|^12)/(|(z : ℝ)|/4)^12) := by
  classical
  let t := |(z : ℝ)|/4
  let P := f.average (fun o u => if t ≤ |(f.cutoff o u : ℝ)| then 1 else 0)
  have ht : 0 < t := by
    have H : (4 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hzLarge
    dsimp [t]
    positivity
  have hP := private_cutoff_markov_twelve f hf t ht
  have hPf : 0 ≤ P := by
    unfold P PrivateRankTests.average Window.expectation
    exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ =>
      mul_nonneg (hf.1 u) (show 0 ≤ (if t ≤ |(f.cutoff o u : ℝ)| then (1 : ℝ) else 0)
        from by split_ifs <;> norm_num)) (by positivity)
  rw [pair_containing_hidden_rows f z hK hsize]
  have hVal (X : Row a.n) := frozen_aggregate_trial_probability f hf z X
  let A := aggregateRank b z
  have hAbs (X : Row a.n) :
      |aggregateTrialPass f z X-(if z ≤ 0 then 1 else 0)| =
        if z > 0 then aggregateTrialPass f z X else 1-aggregateTrialPass f z X := by
    by_cases h : z > 0
    · simp [h,not_le.mpr h,abs_of_nonneg (hVal X).1]
    · simp [h,le_of_not_gt h,abs_of_nonpos (sub_nonpos.mpr (hVal X).2)]
  simp only [hAbs]
  suffices h : (𝔼 X ∈ A, if z > 0 then aggregateTrialPass f z X else 1-aggregateTrialPass f z X) ≤ 2*P from
    h.trans (mul_le_mul_of_nonneg_left hP (by norm_num))
  by_cases hClip : z ≤ 2*L
  · let s := z/2
    have hs : s ∈ Icc (max (-(M : ℤ)) (z-L)) (min L (z+M)) := by
      apply mem_Icc.mpr
      constructor
      · apply max_le <;> dsimp [s] <;> omega
      · apply le_min <;> dsimp [s] <;> omega
    have H := pair_aggregate_midpoint_tail f hf hm hM hN z s hs hsize
    let b₀ (j : ℤ) (o : ChainOrders b) (u : Fin f.count) :=
      if (if z > 0 then j ≤ f.cutoff o u else f.cutoff o u < j) then (1 : ℝ) else 0
    have hHalves (j : ℤ) (hj : j = s ∨ j = z-s) : f.average (b₀ j) ≤ P := by
      unfold PrivateRankTests.average Window.expectation P
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro o _
      apply sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (hf.1 u)
      by_cases hSign : z > 0
      · have hz' : 4 ≤ z := by rwa [abs_of_pos hSign] at hzLarge
        have hj' : z ≤ 4*j := by rcases hj with rfl | rfl <;> dsimp [s] <;> omega
        have hT' : t ≤ (j : ℝ) := by
          have hzR : (0 : ℝ) < z := by exact_mod_cast hSign
          rw [show t = (z : ℝ)/4 by dsimp [t]; rw [abs_of_pos hzR]]
          exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by exact_mod_cast (show z ≤ j*4 by omega))
        simp only [b₀,if_pos hSign]
        by_cases hu : j ≤ f.cutoff o u
        · have hut : (j : ℝ) ≤ (f.cutoff o u : ℝ) := by exact_mod_cast hu
          simp only [if_pos hu,if_pos (hT'.trans (hut.trans (le_abs_self _))),le_refl]
        · simp only [if_neg hu]
          exact (by split_ifs <;> norm_num)
      · have hz' : z ≤ -4 := by rw [abs_of_nonpos (le_of_not_gt hSign)] at hzLarge; omega
        have hj' : z ≤ 4*j ∨ 4*j ≤ z := le_total _ _
        have hj'' : 4*j ≤ z := by rcases hj with rfl | rfl <;> dsimp [s] <;> omega
        have hT' : t ≤ -(j : ℝ) := by
          have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hSign
          rw [show t = -(z : ℝ)/4 by dsimp [t]; rw [abs_of_nonpos hzR]]
          exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by
            have J : 4*(j : ℝ) ≤ z := by exact_mod_cast hj''
            linarith)
        simp only [b₀,if_neg hSign]
        by_cases hu : f.cutoff o u < j
        · have hut : (f.cutoff o u : ℝ) ≤ (j : ℝ) := by exact_mod_cast hu.le
          simp only [if_pos hu,if_pos (hT'.trans ((neg_le_neg hut).trans (neg_le_abs _))),le_refl]
        · simp only [if_neg hu]
          exact (by split_ifs <;> norm_num)
    refine (le_trans ?_ (add_le_add (hHalves s (Or.inl rfl)) (hHalves (z-s) (Or.inr rfl)))).trans_eq (by ring)
    by_cases hSign : z > 0
    · simpa only [if_pos hSign,b₀,A] using H
    · by_cases hA : A.Nonempty
      · rw [show (𝔼 X ∈ A, if z > 0 then aggregateTrialPass f z X else 1-aggregateTrialPass f z X) =
          1-(𝔼 X ∈ A, aggregateTrialPass f z X) by
          simp only [if_neg hSign,expect_sub_distrib,expect_const hA]]
        simpa only [if_neg hSign,b₀,A] using H
      · have hAvg (j : ℤ) : 0 ≤ f.average (b₀ j) := by
          unfold PrivateRankTests.average Window.expectation
          apply div_nonneg _ (Nat.cast_nonneg (α := ℝ) _)
          apply sum_nonneg
          intro o _
          apply sum_nonneg
          intro u _
          apply mul_nonneg (hf.1 u)
          change 0 ≤ b₀ j o u
          exact probability_indicator_nonneg _
        rw [not_nonempty_iff_eq_empty.mp hA,expect_empty]
        exact add_nonneg (hAvg _) (hAvg _)
  · have hZero (X : Row a.n) : aggregateTrialPass f z X = 0 :=
      aggregate_trial_above_clip f z (lt_of_not_ge hClip) X
    by_cases hSign : z > 0
    · simp only [if_pos hSign,hZero]
      rw [expect_eq_sum_div_card,sum_const_zero,zero_div]
      positivity
    · have hAll (o : ChainOrders b) (u : Fin f.count) : t ≤ |(f.cutoff o u : ℝ)| := by
        have hUpper := (clippedCutoff_bounds (-(M : ℤ)) L
          (hf.2.2 u).2.2.2.2.2.2.1 (fun j => f.test u j ((chainOfOrders o).row j) = true)).2
        have H : (f.cutoff o u : ℝ) ≤ L := by exact_mod_cast hUpper
        have H' : (z : ℝ) > 2*(L : ℝ) := by exact_mod_cast lt_of_not_ge hClip
        have hZ : (z : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hSign
        rw [show t = -(z : ℝ)/4 by dsimp [t]; rw [abs_of_nonpos hZ]]
        exact (show -(z : ℝ)/4 ≤ -(f.cutoff o u : ℝ) by linarith).trans (neg_le_abs _)
      have hMass : P = 1 := by
        unfold P PrivateRankTests.average
        rw [show ∀ g : ChainOrders b → ℝ, expectation univ g = 𝔼 o, g o from
        fun g => (expect_eq_sum_div_card _ _).symm]
        simp only [if_pos (hAll _ _),mul_one,hf.2.1,expect_const univ_nonempty]
      simp only [if_neg hSign,hZero,sub_zero,hMass]
      exact (expect_le_expect (g := fun _ => (1 : ℝ)) (fun _ _ => le_rfl)).trans
        (by by_cases hA : A.Nonempty <;> simp [hA,not_nonempty_iff_eq_empty.mp])

end WindowRanks

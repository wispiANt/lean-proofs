module

public import Joined.ActualFirstStopClip
public import Joined.ActualFirstStopReplacement
public import Joined.FrozenAggregateCoordinates
public import Joined.PairAvoidingContinuation

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 850000

/-- The actual finite first-stop approximation, on the short window
with physical room in both parts. -/
theorem pair_first_stop_approximation {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ M)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hSize : b.K+b.g = a.d) :
    f.average (fun o u =>
      |(f.cutoff o u : ℝ)-pairProjectionFieldValue f ((chainOfOrders o).row (f.cutoff o u))|) ≤
      4*mergerGain f+32*(M : ℝ)^2/b.K := by
  classical
  let I := Icc (-(M : ℤ)) L
  let Z := Ioc (-2*(M : ℤ)) (L+L)
  let J := I ×ˢ Z
  let k (i : ℤ) := ((b.K : ℤ)+i).toNat
  let l (i : ℤ) := ((b.g : ℤ)-i).toNat
  let F := pairContainingField f
  let G := pairAvoidingContinuedField f
  let v (i : ℤ) (U : Row b.m) (V : Row b.N) (x : Fin b.m) :=
    𝔼 y ∈ V, (private_rank_mean f i (rankPairRow b hm (U,V)) -
      private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y)))
  let d (p : ℤ × ℤ) (U : Row b.m) (V : Row b.N) (X : Row b.m) (Y : Row b.N) :=
    |(F p.2).test (rankPairRow b hm (U ∪ X,V ∪ Y))-(G (p.2-p.1)).test (rankPairRow b hm (X,Y))|
  let e (p : ℤ × ℤ) := 𝔼 U ∈ slice b.m (k p.1), 𝔼 V ∈ slice b.N (l p.1),
    (𝔼 x ∈ Uᶜ, v p.1 U V x)*
      (𝔼 X ∈ Uᶜ.powersetCard (G (p.2-p.1)).insideSize,
        𝔼 Y ∈ Vᶜ.powersetCard (G (p.2-p.1)).outsideSize, d p U V X Y)
  let D (p : ℤ × ℤ) := 𝔼 A ∈ slice b.m (F p.2).insideSize,
    𝔼 B ∈ slice b.N (F p.2).outsideSize, pairFrozenReplacementCost f hm p.2 p.1 A B
  let P := Real.sqrt ((b.K : ℝ)/2)
  have hP : 0 < P := Real.sqrt_pos.2
    (div_pos (by exact_mod_cast (show 0 < b.K by omega)) (by norm_num))
  have hGain : 0 ≤ mergerGain f := sum_nonneg fun z _ =>
    div_nonneg (sum_nonneg fun A _ =>
      mul_nonneg (frozen_aggregate_trial_probability f hf z A).1
        (sub_nonneg.mpr (frozen_aggregate_trial_probability f hf z A).2)) (by positivity)
  have hTest (j : ℤ) (X : Row a.n) : (G j).test X ∈ Set.Icc 0 1 := by
    change privateRankContinued f j X ∈ Set.Icc 0 1
    unfold privateRankContinued
    split_ifs
    · exact ⟨by norm_num,by norm_num⟩
    · exact ⟨by norm_num,by norm_num⟩
    · exact private_rank_mean_mem_unit f hf j X
  have hPoint (p : ℤ × ℤ) (hp : p ∈ J) :
      0 ≤ e p ∧ e p ≤ D p+Real.sqrt (e p)/P ∧
      f.average (fun o u => if f.cutoff o u = p.1 then
        |(F p.2).value b ((chainOfOrders o).row p.1)-
          pairAvoidingExtended f (p.2-p.1) ((chainOfOrders o).row p.1)| else 0) ≤ e p := by
    obtain ⟨hi,hz⟩ := mem_product.mp hp
    have hi' : p.1 ∈ Icc (-(M : ℤ)) (M : ℤ) :=
      mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hHi⟩
    have hz' : p.2 ∈ Icc (-2*(M : ℤ)) (2*(M : ℤ)) :=
      mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,by have := (mem_Ioc.mp hz).2; omega⟩
    have hr := pair_rank_physical_room b M hKM hgM hKi hgi p.1 p.2 hi' hz'
    dsimp only at hr
    have h0 : 0 ≤ (b.K : ℤ)+p.1 := by have := (mem_Icc.mp hi').1; omega
    have h1 : (b.K : ℤ)+p.1 < b.m := by have := (mem_Icc.mp hi').2; omega
    have h2 : 0 < (b.g : ℤ)-p.1 := by have := (mem_Icc.mp hi').2; omega
    have h3 : (b.g : ℤ)-p.1 ≤ b.N := by have := (mem_Icc.mp hi').1; omega
    let A := F p.2
    let B := G (p.2-p.1)
    have hSizeI : A.insideSize = k p.1+B.insideSize := hr.2.2.1.symm
    have hSizeO : A.outsideSize = l p.1+B.outsideSize := hr.2.2.2.1.symm
    have hFitI : A.insideSize ≤ b.m := hr.2.2.2.2.1
    have hFitO : A.outsideSize ≤ b.N := hr.2.2.2.2.2.1
    have hk' : 2 ≤ B.insideSize := hr.2.2.2.2.2.2.1
    have hHalf : (b.K : ℝ)/2 ≤ B.insideSize := hr.2.2.2.2.2.2.2.2.1
    obtain ⟨H0,H1,H2⟩ := actual_first_stop_replacement f hf hm p.1 (mem_Icc.mp hi).1 (mem_Icc.mp hi').2
      h0 h1 h2 h3 A B rfl rfl (frozen_aggregate_trial_probability f hf p.2) (hTest _) hSizeI hSizeO
      hk' hFitI hFitO
    let D' := 𝔼 W ∈ slice b.m A.insideSize, 𝔼 Z ∈ slice b.N A.outsideSize,
      𝔼 U ∈ W.powersetCard (k p.1), 𝔼 V ∈ Z.powersetCard (l p.1),
        (𝔼 x ∈ W \ U, v p.1 U V x)*d p U V (W \ U) (Z \ V)
    have hNorm' : e p ≤ D'+Real.sqrt (e p)/Real.sqrt (B.insideSize : ℝ) := H1
    have heD : D' = D p := by
      apply expect_congr rfl
      intro W _
      apply expect_congr rfl
      intro Z _
      change (𝔼 U ∈ W.powersetCard (k p.1), 𝔼 V ∈ Z.powersetCard (l p.1),
        (𝔼 x ∈ W \ U, v p.1 U V x)*d p U V (W \ U) (Z \ V)) =
        pairFrozenReplacementCost f hm p.2 p.1 W Z
      change _ = 𝔼 U ∈ W.powersetCard (k p.1), 𝔼 V ∈ Z.powersetCard (l p.1),
        (𝔼 x ∈ W \ U, v p.1 U V x) *
          |aggregateTrialPass f p.2 (rankPairRow b hm (W,Z)) -
            privateRankContinued f (p.2-p.1) (rankPairRow b hm (W \ U,Z \ V))|
      apply expect_congr rfl
      intro U hU
      apply expect_congr rfl
      intro V hV
      dsimp only [d]
      rw [union_sdiff_of_subset (mem_powersetCard.mp hU).1,
        union_sdiff_of_subset (mem_powersetCard.mp hV).1]
      rfl
    have hNorm : e p ≤ D p+Real.sqrt (e p)/Real.sqrt (B.insideSize : ℝ) := heD ▸ hNorm'
    refine ⟨H0,hNorm.trans (add_le_add (le_refl _) ?_),?_⟩
    · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hP (Real.sqrt_le_sqrt hHalf)
    · refine le_trans (le_of_eq ?_) H2
      unfold PrivateRankTests.average Window.expectation
      congr 1
      apply sum_congr rfl
      intro o _
      apply sum_congr rfl
      intro u _
      congr 1
      dsimp only
      split_ifs with hStop
      · let U := orderedPrefix o.1 (k p.1)
        let V := orderedPrefix o.2 (l p.1)
        have hU : B.insideSize ≤ Uᶜ.card := by
          rw [card_compl,Fintype.card_fin]
          have hCU : U.card = k p.1 := prefix_permutation_card o.1 (by omega)
          rw [hCU]
          omega
        have hV : B.outsideSize ≤ Vᶜ.card := by
          rw [card_compl,Fintype.card_fin]
          have hCV : V.card = l p.1 := prefix_permutation_card o.2 (by omega)
          rw [hCV]
          omega
        rw [chain_row_as_rank_pair hm o p.1]
        change |A.value b (rankPairRow b hm (U,V))-pairAvoidingExtended f (p.2-p.1)
          (rankPairRow b hm (U,V))| =
          |A.value b (rankPairRow b hm (U,V))-B.value b (rankPairRow b hm (U,V))|
        rw [pair_avoiding_continued_field_value f hf hm hHi (p.2-p.1) U V hU hV]
      · rfl
  have hD : (∑ p ∈ J, D p) ≤ 2*mergerGain f := by
    rw [sum_product,sum_comm]
    calc
      _ ≤ ∑ z ∈ Z, 𝔼 A ∈ slice b.m (F z).insideSize, 𝔼 B ∈ slice b.N (F z).outsideSize,
          2*(aggregateTrialPass f z (rankPairRow b hm (A,B))*
            (1-aggregateTrialPass f z (rankPairRow b hm (A,B)))) := by
        apply sum_le_sum
        intro z hz
        dsimp only [D]
        simp only [← expect_sum_comm]
        apply expect_le_expect
        intro A hA
        apply expect_le_expect
        intro B hB
        exact (pair_frozen_replacement_budget f hf hm hLo hHi hKM hgM hKi hgi z
          (mem_Ioc.mp hz).1.le (by have := (mem_Ioc.mp hz).2; omega) A B
          (mem_powersetCard.mp hA).2 (mem_powersetCard.mp hB).2).trans_eq (by ring)
      _ = _ := by
        unfold mergerGain
        rw [mul_sum]
        have hZeq : Z = Ioc (-(↑(M+M) : ℤ)) (L+L) := by
          dsimp only [Z]
          congr 1
          push_cast
          ring
        refine sum_congr hZeq ?_
        · intro z hz
          let K := (F z).insideSize
          let R := (F z).outsideSize
          have hz' : z ∈ Z := by simpa only [hZeq] using hz
          obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz'
          have hK : (K : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
          have hR : (R : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
          have hKR : K+R = a.d+a.d := by
            exact_mod_cast (show (K : ℤ)+R = (a.d : ℤ)+a.d by omega)
          simp_rw [← mul_expect]
          rw [Window.expectation,← expect_eq_sum_div_card]
          exact congrArg (fun t : ℝ => 2*t) (frozen_aggregate_rank_expectation b hm K R z hKR hK
            (fun A => aggregateTrialPass f z A*(1-aggregateTrialPass f z A))).symm
  have hE :
      f.average (fun o u =>
        |(f.cutoff o u : ℝ)-pairProjectionFieldValue f ((chainOfOrders o).row (f.cutoff o u))|) ≤
      ∑ p ∈ J, e p := by
    refine (pair_projection_first_stop_budget_clip f hf hLo hHi).trans ?_
    rw [sum_product]
    exact sum_le_sum fun i hi => sum_le_sum fun z hz => (hPoint (i,z) (mem_product.mpr ⟨hi,hz⟩)).2.2
  by_cases hM : M = 0
  · have hZ : Z = ∅ := by
      have hLL : L = 0 := by omega
      simp [Z,hM,hLL]
    have hJ : J = ∅ := by simp [J,hZ]
    rw [hJ,sum_empty] at hE
    exact hE.trans (by simp [hM,hGain])
  have hCard : (J.card : ℝ) ≤ (4*(M : ℝ))^2 := by
    have hI : I.card ≤ 3*M := by
      rw [Int.card_Icc]
      have h' : L+1-(-(M : ℤ)) ≤ (3*M : ℕ) := by push_cast; omega
      exact Int.toNat_le.mpr h'
    have hZ : Z.card ≤ 4*M := by
      rw [Int.card_Ioc]
      have h' : L+L-(-2*(M : ℤ)) ≤ (4*M : ℕ) := by push_cast; omega
      exact Int.toNat_le.mpr h'
    have H : J.card ≤ (3*M)*(4*M) := by
      rw [card_product]
      exact Nat.mul_le_mul hI hZ
    have H' : (J.card : ℝ) ≤ (3*(M : ℝ))*(4*(M : ℝ)) := by exact_mod_cast H
    exact H'.trans (by nlinarith only [sq_nonneg (M : ℝ)])
  refine hE.trans ((first_stop_error_budget J e D 4 P M (mergerGain f) (by norm_num) hP
    (by positivity) hGain (fun p hp => (hPoint p hp).1) hCard
    (fun p hp => (hPoint p hp).2.1) hD).trans_eq ?_)
  dsimp only [P]
  rw [div_pow,Real.sq_sqrt (by positivity : 0 ≤ (b.K : ℝ)/2)]
  congr 1
  ring

end WindowRanks

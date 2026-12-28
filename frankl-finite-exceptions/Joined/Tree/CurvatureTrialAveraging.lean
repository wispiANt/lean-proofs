module

public import Joined.Tree.CurvatureTrialProfiles

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Centered row test averaged over precisely the private coins of
the original cutoff. -/
noncomputable def curvatureTrialMeanProfile {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (i : ℤ) (X : Row a.n) : ℝ :=
  ∑ u, f.weight u*curvatureTrialProfile f u i X

theorem curvature_trial_mean_profile_abs {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (i : ℤ) (X : Row a.n) :
    |curvatureTrialMeanProfile f i X| ≤ 1 := by
  unfold curvatureTrialMeanProfile
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := f.weight) fun u _ => ?_).trans_eq hf.2.1)
  rw [abs_mul,abs_of_nonneg (hf.1 u)]
  exact mul_le_of_le_one_right (hf.1 u) (curvature_trial_profile_abs f u i X)

private theorem curvature_trial_bit_average {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (z : ℤ) (A : Row a.n) :
    aggregateTerm f z A =
      𝔼 o : AggregateOrders (initialSegment a.n b.m) A, ∑ u, ∑ v, (f.weight u*f.weight v)*
        ((if aggregateRemainderBit f z A (aggregateFirstStopRank f z A (o,u)) (o,u) v
          then (1 : ℝ) else 0)-(if z ≤ 0 then 1 else 0)) := by
  unfold aggregateTerm
  have hMass (t : ℝ) : (∑ u, ∑ v, (f.weight u*f.weight v)*t) = t := by
    simp only [mul_assoc,← mul_sum,← sum_mul,hf.2.1,one_mul]
  simp only [mul_sub,sum_sub_distrib,hMass,expect_sub_distrib,Fintype.expect_const]
  congr 1
  unfold aggregateTrialPass Window.expectation
  rw [← expect_eq_sum_div_card]
  refine expect_congr rfl fun o _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold aggregateRemainderBit aggregateFirstStopRank
  dsimp only
  split_ifs <;> simp_all <;> omega

/-- Average the actual frozen trial identity in the two private
coins. In the product term the averaged tests remain separate. -/
theorem curvature_actual_trial_average_expansion {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ)) (z : ℤ) (hz : -2*(M : ℤ) ≤ z)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card) :
    let A := rankPairRow b hm (U,V)
    let F (o : AggregateOrders (initialSegment a.n b.m) A) (i : ℤ) :=
      curvatureTrialMeanProfile f i (aggregatePrefix b A o i)
    let G (o : AggregateOrders (initialSegment a.n b.m) A) (i : ℤ) :=
      curvatureTrialMeanProfile f (z-i) (aggregateRemainder b A o i (z-i))
    aggregateTerm f z A =
      𝔼 o : AggregateOrders (initialSegment a.n b.m) A, (G o 0+F o z+
        ∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F o i*(G o i-G o (i-1))) := by
  intro A F G
  rw [curvature_trial_bit_average f hf z A]
  refine expect_congr rfl fun (o : AggregateOrders (initialSegment a.n b.m) A) _ => ?_
  let F₀ (u : Fin f.count) (i : ℤ) := curvatureTrialProfile f u i (aggregatePrefix b A o i)
  let G₀ (v : Fin f.count) (i : ℤ) :=
    curvatureTrialProfile f v (z-i) (aggregateRemainder b A o i (z-i))
  let J := Ioc (-(M : ℤ)) (M : ℤ)
  have hPoint (u v : Fin f.count) :
      (if aggregateRemainderBit f z A (aggregateFirstStopRank f z A (o,u)) (o,u) v then (1 : ℝ) else 0)-
        (if z ≤ 0 then 1 else 0) =
        G₀ v 0+F₀ u z+∑ i ∈ J, F₀ u i*(G₀ v i-G₀ v (i-1)) :=
    curvature_frozen_trial_profiles f hf hm hLo hHi z hz U V hU hV o u v
  have hsum (X Y : Fin f.count → ℝ) :
      (∑ u, ∑ v, (f.weight u*f.weight v)*(X u*Y v)) =
        (∑ u, f.weight u*X u)*(∑ v, f.weight v*Y v) := by
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hSingle₁ : (∑ u, ∑ v, (f.weight u*f.weight v)*G₀ v 0) = G o 0 := by
    rw [show G o 0 = ∑ v, f.weight v*G₀ v 0 from rfl]
    simp only [mul_assoc,← mul_sum,← sum_mul,hf.2.1,one_mul]
  have hSingle₂ : (∑ u, ∑ v, (f.weight u*f.weight v)*F₀ u z) = F o z := by
    rw [sum_comm]
    rw [show F o z = ∑ u, f.weight u*F₀ u z from rfl]
    simp only [mul_right_comm (f.weight _) (f.weight _) (F₀ _ _),← mul_sum,← sum_mul,hf.2.1,mul_one]
  have hDouble (i : ℤ) :
      (∑ u, ∑ v, (f.weight u*f.weight v)*(F₀ u i*(G₀ v i-G₀ v (i-1)))) =
        F o i*(G o i-G o (i-1)) := by
    rw [hsum]
    simp only [F,G,F₀,G₀,curvatureTrialMeanProfile,mul_sub,sum_sub_distrib]
  simp only [hPoint]
  change (∑ u, ∑ v, (f.weight u*f.weight v)*
    (G₀ v 0+F₀ u z+∑ i ∈ J, F₀ u i*(G₀ v i-G₀ v (i-1)))) = _
  simp only [mul_add,sum_add_distrib,mul_sum]
  rw [hSingle₁,hSingle₂]
  have he :
      (∑ u, ∑ v, ∑ i ∈ J, (f.weight u*f.weight v)*(F₀ u i*(G₀ v i-G₀ v (i-1)))) =
        ∑ i ∈ J, F o i*(G o i-G o (i-1)) := by
    rw [sum_congr rfl (fun u _ => sum_comm (s := univ) (t := J)
      (f := fun v i => (f.weight u*f.weight v)*(F₀ u i*(G₀ v i-G₀ v (i-1))))),
      sum_comm (s := univ) (t := J)]
    exact sum_congr rfl fun i _ => hDouble i
  rw [he]

end WindowTree

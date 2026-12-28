module

public import Joined.Tree.CurvatureActualTrialExpansion

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Centered pass bit with the same constant extensions at both ends
as the stopped row test. -/
noncomputable def curvatureTrialProfile {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (u : Fin f.count) (i : ℤ) (X : Row a.n) : ℝ :=
  (if i ≤ -(M : ℤ) then 1 else if L < i then 0 else if f.test u i X then 1 else 0)-
    (if i ≤ 0 then 1 else 0)

theorem curvature_trial_profile_abs {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (u : Fin f.count) (i : ℤ) (X : Row a.n) :
    |curvatureTrialProfile f u i X| ≤ 1 := by
  unfold curvatureTrialProfile
  split_ifs <;> norm_num

theorem curvature_trial_profile_zero {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hHi : L ≤ (M : ℤ)) (u : Fin f.count) (i : ℤ) (X : Row a.n)
    (hi : i ∉ Ioc (-(M : ℤ)) (M : ℤ)) :
    curvatureTrialProfile f u i X = 0 := by
  rw [mem_Ioc] at hi
  unfold curvatureTrialProfile
  by_cases h : i ≤ -(M : ℤ)
  · simp only [h,show i ≤ 0 by omega,ite_true,sub_self]
  · simp only [h,show L < i by omega,show ¬ i ≤ 0 by omega,ite_true,ite_false,sub_self]

private theorem curvature_frozen_prefix_profile {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card)
    (o : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (U,V))) (u : Fin f.count) (i : ℤ) :
    let A := rankPairRow b hm (U,V)
    let t := aggregateFullFirstStopRank f A (o,u)
    (if i ≤ t then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0) =
      curvatureTrialProfile f u i (aggregatePrefix b A o i) := by
  intro A t
  obtain ⟨h₁,h₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L hLo
    (fun j => f.test u j (aggregatePrefix b A o j) = true)
  change -(M : ℤ) ≤ t at h₁
  change t ≤ L at h₂
  unfold curvatureTrialProfile
  congr 1
  by_cases hlo : i ≤ -(M : ℤ)
  · rw [if_pos hlo,if_pos (hlo.trans h₁)]
  · rw [if_neg hlo]
    by_cases hhi : L < i
    · rw [if_pos hhi,if_neg (by omega)]
    · rw [if_neg hhi]
      have he := frozen_full_stop_agrees f hf hm U V hU hV (o,u) i
        (mem_Icc.mpr ⟨by omega,by omega⟩)
      have hi : i ≠ -(M : ℤ) := by omega
      rw [or_iff_right hi] at he
      simp only [A,t,← he, Bool.if_true_right]

/-- The centered trial expansion in terms of evaluations of the
original row tests, with the adjacent suffix at the preceding split. -/
theorem curvature_frozen_trial_profiles {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ)) (z : ℤ) (hz : -2*(M : ℤ) ≤ z)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card)
    (o : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (U,V))) (u v : Fin f.count) :
    let A := rankPairRow b hm (U,V)
    let F (i : ℤ) := curvatureTrialProfile f u i (aggregatePrefix b A o i)
    let G (i : ℤ) := curvatureTrialProfile f v (z-i) (aggregateRemainder b A o i (z-i))
    (if aggregateRemainderBit f z A (aggregateFirstStopRank f z A (o,u)) (o,u) v then (1 : ℝ) else 0)-
      (if z ≤ 0 then 1 else 0) = G 0+F z+
        ∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), F i*(G i-G (i-1)) := by
  intro A F G
  have hF := curvature_frozen_prefix_profile f hf hm hLo U V hU hV o u
  have hG (i : ℤ) : (if aggregateFullRemainderBit f z A i (o,u) v then (1 : ℝ) else 0)-
      (if z ≤ i then 1 else 0) = G i := by
    unfold G curvatureTrialProfile aggregateFullRemainderBit
    dsimp only
    simp only [show z-i ≤ 0 ↔ z ≤ i by omega]
    split_ifs <;> simp_all
  have h := curvature_actual_frozen_trial_expansion_full f hf hm hLo hHi z hz U V hU hV o u v
  dsimp only at h
  simpa only [A,F,hF,hG,sub_zero] using h

end WindowTree

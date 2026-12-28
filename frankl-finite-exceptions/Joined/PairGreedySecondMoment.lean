module

public import Joined.GroupMergerIdentity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The square test in the signed merger identity keeps the disjoint
rank covariance with coefficient two. The remaining term involves
only the exchange from disjointness to one overlap. -/
theorem pair_greedy_square_comparison {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M)
    (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hRange : ∀ z ∈ Icc D.low D.high ×ˢ Icc E.low E.high,
      |2*((((Prod.fst z) : ℤ) : ℝ)+(((Prod.snd z) : ℤ) : ℝ))-3| ≤ R)
    (hJump : ∀ z ∈ Icc D.low D.high ×ˢ Icc E.low E.high,
      |groupJoint D E false (Prod.fst z) (Prod.snd z) - groupJoint D E true (Prod.fst z) (Prod.snd z)| ≤ c)
    (hIdentity :
      let φ (x : ℤ) := (x : ℝ)^2
      let Δ (x : ℤ) := φ x-φ (x-1)
      let Q : Finset (ℤ × ℤ) := Icc D.low D.high ×ˢ Icc E.low E.high
      mergedMean D E φ-independentGroupMean D E φ =
        (∑ z ∈ Q, (Δ ((Prod.fst z)+(Prod.snd z))-Δ ((Prod.fst z)+(Prod.snd z)-1))*
          (groupJoint D E false (Prod.fst z) (Prod.snd z)-groupSurvival D (Prod.fst z)*groupSurvival E (Prod.snd z)))+
        ∑ z ∈ Q, Δ ((Prod.fst z)+(Prod.snd z)-1)*(groupJoint D E false (Prod.fst z) (Prod.snd z)-groupJoint D E true (Prod.fst z) (Prod.snd z))) :
    let Q : Finset (ℤ × ℤ) := Icc D.low D.high ×ˢ Icc E.low E.high
    |mergedMean D E (fun x => (x : ℝ)^2)-independentGroupMean D E (fun x => (x : ℝ)^2) -
       2*(Q.sum (fun z : ℤ × ℤ => groupJoint D E false z.1 z.2 - groupSurvival D z.1*groupSurvival E z.2))| ≤
      (Q.card : ℝ)*R*c := by
  intro Q
  let Δ (x : ℤ) := (x : ℝ)^2-((x-1 : ℤ) : ℝ)^2
  have hΔ (x : ℤ) : Δ x = 2*(x : ℝ)-1 := by
    unfold Δ
    push_cast
    ring
  have hSecond (z : ℤ × ℤ) : Δ ((Prod.fst z)+(Prod.snd z))-Δ ((Prod.fst z)+(Prod.snd z)-1) = 2 := by
    rw [hΔ,hΔ]
    push_cast
    ring
  let cov (z : ℤ × ℤ) := groupJoint D E false z.1 z.2-groupSurvival D z.1*groupSurvival E z.2
  let jump (z : ℤ × ℤ) := groupJoint D E false z.1 z.2-groupJoint D E true z.1 z.2
  let W (z : ℤ × ℤ) := Δ (z.1+z.2-1)*jump z
  have H : mergedMean D E (fun x => (x : ℝ)^2)-independentGroupMean D E (fun x => (x : ℝ)^2) =
      2*(Q.sum cov)+Q.sum W := by
    change _ = Q.sum (fun z => (Δ (z.1+z.2)-Δ (z.1+z.2-1))*cov z)+Q.sum W at hIdentity
    simpa only [hSecond,← mul_sum] using hIdentity
  change |mergedMean D E (fun x => (x : ℝ)^2)-independentGroupMean D E (fun x => (x : ℝ)^2)-
    2*(Q.sum cov)| ≤ _
  rw [H,show 2*(Q.sum cov)+Q.sum W-2*(Q.sum cov) = Q.sum W by ring]
  refine (abs_sum_le_sum_abs W Q).trans ?_
  calc
    _ ≤ ∑ z ∈ Q, R*c := by
      apply sum_le_sum
      intro z hz
      dsimp only [W,jump]
      rw [abs_mul,hΔ]
      push_cast
      rw [show (2*((((Prod.fst z) : ℤ) : ℝ)+(((Prod.snd z) : ℤ) : ℝ)-1)-1) = 2*((((Prod.fst z) : ℤ) : ℝ)+(((Prod.snd z) : ℤ) : ℝ))-3 by ring]
      exact mul_le_mul (hRange z hz) (hJump z hz) (abs_nonneg _) hR
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end WindowRanks

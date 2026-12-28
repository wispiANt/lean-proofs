module

public import Joined.AggregateSquareTail
public import Joined.FiniteProductSumVariance
public import Joined.FrozenCutoffRestriction

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A pair trial is zero above the sum of the two upper cutoffs. -/
theorem aggregate_trial_above_clip {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (hz : 2*L < z) (A : Row a.n) :
    aggregateTrialPass f z A = 0 := by
  classical
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min L (z+M)
  have h : hi < lo := by dsimp [lo,hi]; omega
  have hclip (P : ℤ → Prop) : clippedCutoff (lo-1) hi P < lo := by
    unfold clippedCutoff
    have hJ : Ioc (lo-1) hi = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := mem_Ioc.mp hj
      omega
    simp [hJ]
  unfold aggregateTrialPass
  simp only [Window.expectation]
  suffices hZero : ∀ o : AggregateOrders (initialSegment a.n b.m) A,
      (∑ u, ∑ v,
        let i := clippedCutoff (lo-1) hi
          (fun j => j = -(M : ℤ) ∨ f.test u j (aggregatePrefix b A o j) = true)
        f.weight u*f.weight v*
          (if i < lo then (0 : ℝ)
            else if z-i ≤ -(M : ℤ) then 1
            else if f.test v (z-i) (aggregateRemainder b A o i (z-i)) then 1 else 0)) = 0 by
    change (∑ o, _) / _ = _
    rw [sum_eq_zero (fun o _ => hZero o),zero_div]
  intro o
  simp [hclip]

/-- On a fixed central aggregate the extension variance recorded in the
pair experiment and the squared sum of its conditional means are
bounded by the weighted aggregate tails. -/
theorem aggregate_private_second_moment_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (S : Row a.n) (lo hi : ℤ)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hExt : ∀ z ∈ Ioc lo hi, (aggregateExtensions b S z).Nonempty) :
    let J := Ioc lo hi
    let A z := aggregateExtensions b S z
    let F (z : ℤ) (X : Row a.n) := aggregateTrialPass f z X-(if z ≤ 0 then 1 else 0)
    let μ (z : ℤ) := 𝔼 X ∈ A z, F z X
    (∑ z ∈ J, μ z)^2+(∑ z ∈ J, 𝔼 X ∈ A z, (F z X-μ z)^2) ≤
      ∑ z ∈ J, (2*(z : ℝ)-1)*μ z := by
  classical
  intro J A F μ
  let P (z : J) := A z.val
  let G (z : J) (X : Row a.n) := F z.val X
  have hP (z : J) : (P z).Nonempty := hExt z.val z.property
  let W := Fintype.piFinset P
  have H := finite_product_sum_second_moment P hP G
  dsimp only [G,P] at H
  change (𝔼 f' ∈ W, (∑ z : J, F z.val (f' z))^2) =
    (∑ z : J, μ z.val)^2+∑ z : J, 𝔼 X ∈ A z.val, (F z.val X-μ z.val)^2 at H
  have hSumMean := J.sum_coe_sort μ
  have hVar := J.sum_coe_sort (fun z => 𝔼 X ∈ A z, (F z X-μ z)^2)
  rw [hSumMean,hVar] at H
  rw [← H]
  let d (z : J) (f' : J → Row a.n) := (2*(z.val : ℝ)-1)*F z.val (f' z)
  have hBound (f' : J → Row a.n) (_ : f' ∈ W) :
      (∑ z : J, F z.val (f' z))^2 ≤ ∑ z : J, d z f' := by
    let a (z : ℤ) := if hz : z ∈ J then aggregateTrialPass f z (f' ⟨z,hz⟩) else 0
    have H' := aggregate_square_tail_bound lo hi hlo hhi a (fun z hz => by
      dsimp only [a]
      rw [dif_pos hz]
      exact frozen_aggregate_trial_probability f hf z (f' ⟨z,hz⟩))
    rw [← J.sum_coe_sort,← J.sum_coe_sort] at H'
    have ha (z : J) : a z.val = aggregateTrialPass f z.val (f' z) := by
      dsimp only [a]
      rw [dif_pos z.property]
    simpa only [ha,F,d] using H'
  refine (expect_le_expect hBound).trans_eq ?_
  simp only [W,expect_sum_comm]
  have hLin (z : J) : (𝔼 f' ∈ Fintype.piFinset P, d z f') = (2*(z.val : ℝ)-1)*μ z.val := by
    rw [show (𝔼 f' ∈ Fintype.piFinset P, d z f') =
      𝔼 f' ∈ Fintype.piFinset P, (2*(z.val : ℝ)-1)*G z (f' z) from rfl,
      ← mul_expect,finite_product_expect_coordinate P hP z (G z)]
  rw [sum_congr rfl (fun z _ => hLin z)]
  exact J.sum_coe_sort (fun z : ℤ => (2*(z : ℝ)-1)*μ z)

end WindowRanks

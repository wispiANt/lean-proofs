module

public import Joined.Tree.CurvatureAmbientTrial
public import Joined.Tree.CurvatureTrialRectangle

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Sum the actual weighted trial expansion over aggregate ranks
and reindex the two interaction terms by the individual row ranks. -/
theorem curvature_actual_trial_rank_sum {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hSize : b.K+b.g = a.d)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ)) (w : Row a.n → ℝ) :
    let J := Ioc (-(M : ℤ)) (M : ℤ)
    let Z := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
    let F := curvatureAmbientFirst f hm
    let G := curvatureAmbientSecond f hm
    let A := curvatureAmbientAggregate hm
    (∑ z ∈ Z, 𝔼 X ∈ aggregateRank b z, aggregateTerm f z X*w X) =
      (∑ i ∈ J, 𝔼 o : ChainOrders b, F o i*w (A o i))+
      (∑ j ∈ J, 𝔼 o : ChainOrders b, G o 0 j*w (A o j))+
      ∑ i ∈ J, ∑ j ∈ J,
        ((𝔼 o : ChainOrders b, F o i*G o i j*w (A o (i+j)))-
          (𝔼 o : ChainOrders b, F o i*G o (i-1) j*w (A o (i+j-1)))) := by
  intro J Z F G A
  let p (z : ℤ) := 𝔼 o : ChainOrders b, F o z*w (A o z)
  let q (z : ℤ) := 𝔼 o : ChainOrders b, G o 0 z*w (A o z)
  let U (z i j : ℤ) := 𝔼 o : ChainOrders b, F o i*G o i j*w (A o z)
  let V (z i j : ℤ) := 𝔼 o : ChainOrders b, F o i*G o (i-1) j*w (A o z)
  have hJ : J ⊆ Z := Ioc_subset_Ioc (by omega) (by omega)
  have hp (i : ℤ) (hi : i ∉ J) : p i = 0 := by
    simp only [p,F,curvatureAmbientFirst,curvature_trial_mean_zero_outside f hHi i _ hi,zero_mul]
    simp [expect_eq_sum_div_card]
  have hq (i : ℤ) (hi : i ∉ J) : q i = 0 := by
    simp only [q,G,curvatureAmbientSecond,curvature_trial_mean_zero_outside f hHi i _ hi,zero_mul]
    simp [expect_eq_sum_div_card]
  have hU (z i j : ℤ) :
      (if j ∈ J then U z i j else 0) = U z i j := by
    by_cases hj : j ∈ J
    · simp only [hj,ite_true]
    · simp only [hj,ite_false,U,G,curvatureAmbientSecond,
        curvature_trial_mean_zero_outside f hHi j _ hj,mul_zero,zero_mul]
      simp [expect_eq_sum_div_card]
  have hV (z i j : ℤ) :
      (if j ∈ J then V z i j else 0) = V z i j := by
    by_cases hj : j ∈ J
    · simp only [hj,ite_true]
    · simp only [hj,ite_false,V,G,curvatureAmbientSecond,
        curvature_trial_mean_zero_outside f hHi j _ hj,mul_zero,zero_mul]
      simp [expect_eq_sum_div_card]
  have hExp (z : ℤ) (hz : z ∈ Z) :
      (𝔼 X ∈ aggregateRank b z, aggregateTerm f z X*w X) =
        p z+q z+∑ i ∈ J, (U z i (z-i)-V z i (z-i+1)) := by
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
    rw [curvature_ambient_trial_expansion f hf hm hKM hgM hKi hgi hSize hLo hHi z
      (abs_le.mpr ⟨hz₁.le,hz₂⟩) w]
    simp only [add_mul,sum_mul,mul_sub,sub_mul,expect_sum_comm,expect_add_distrib,expect_sub_distrib,p,q,U,V]
    ring
  rw [sum_congr rfl hExp,sum_add_distrib,sum_add_distrib,
    ← sum_subset hJ (fun i _ hi => hp i hi),
    ← sum_subset hJ (fun i _ hi => hq i hi)]
  have hh := curvature_trial_overlap_reindex M U V
  dsimp only at hh
  have he :
      (∑ z ∈ Z, ∑ i ∈ J, (U z i (z-i)-V z i (z-i+1))) =
      ∑ z ∈ Z, ∑ i ∈ J,
        ((if z-i ∈ J then U z i (z-i) else 0)-(if z-i+1 ∈ J then V z i (z-i+1) else 0)) :=
    sum_congr rfl fun z _ => sum_congr rfl fun i _ => by rw [hU,hV]
  rw [he,hh]

end WindowTree

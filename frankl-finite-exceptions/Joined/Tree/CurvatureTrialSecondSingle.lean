module

public import Joined.CentralPairMarginalLaw
public import Joined.Tree.CurvatureTrialSingleSum

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

/-- The suffix marginal at split zero has the same weighted mean
as the prefix marginal with the two disjoint rows exchanged. -/
theorem curvature_ambient_single_swap {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (j : ℤ) (hj : |j| ≤ (M : ℤ)) (c : Fin a.n → ℝ) (P : ℝ) (h : ℝ → ℝ) :
    (𝔼 o : ChainOrders b, curvatureAmbientSecond f hm o 0 j*h (score c (curvatureAmbientAggregate hm o j)/P)) =
      𝔼 o : ChainOrders b, curvatureAmbientFirst f hm o j*h (score c (curvatureAmbientAggregate hm o j)/P) := by
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  let k := ((b.K : ℤ)+j).toNat
  let l := ((b.g : ℤ)-j).toNat
  have hI : b.K+k ≤ b.m := by dsimp only [k]; omega
  have hO : b.g+l ≤ b.N := by dsimp only [l]; omega
  have he := curvature_actual_disjoint_split_law hm hI hO (fun A B =>
    curvatureTrialMeanProfile f j B*h (score c A/P+score c B/P))
  have he' :
      (𝔼 o : ChainOrders b, curvatureAmbientSecond f hm o 0 j*
        h (score c (curvatureAmbientAggregate hm o j)/P)) =
      disjointRankMean b.K b.g k l (fun U V X Y =>
        curvatureTrialMeanProfile f j (rankPairRow b hm (X,Y))*
          h (score c (rankPairRow b hm (U,V))/P+score c (rankPairRow b hm (X,Y))/P)) := by
    refine (expect_congr rfl (fun o _ => ?_)).trans he
    have hh := curvature_ordinary_aggregate_read hm o 0 j (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
    simp only [zero_add] at hh
    rw [hh,add_div]
    simp only [curvatureAmbientSecond,curvatureAmbientRow,Int.add_zero,Int.sub_zero,Int.toNat_natCast,k,l]
  rw [he',disjoint_rank_mean_symm (by omega : b.K ≤ b.m) (by omega : b.g ≤ b.N)
    (by omega : k ≤ b.m) (by omega : l ≤ b.N),
    curvature_ambient_single_read f hm hKM hgM hKi hgi j hj c P h]
  simp only [k,l]
  congr 1
  funext U V X Y
  rw [add_comm]

end WindowTree

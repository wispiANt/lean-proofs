module

public import Joined.CentralPairConditionalFirst
public import Joined.DisjointPrivateCovariance
public import Joined.PrivateGroupJointLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- On a pair of central disjoint rows, the two completed chains give
the product of their independently resized conditional rank tests. -/
theorem central_private_joint_rank_law {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (i j : ℤ) (F G : Row a.n → ℝ)
    (hiI : ((b.K : ℤ)+i).toNat ≤ b.m) (hjI : ((b.K : ℤ)+j).toNat ≤ b.m)
    (hiO : ((b.g : ℤ)-i).toNat ≤ b.N) (hjO : ((b.g : ℤ)-j).toNat ≤ b.N) :
    let k (z : ℤ) := ((b.K : ℤ)+z).toNat
    let l (z : ℤ) := ((b.g : ℤ)-z).toNat
    let P := disjointPrefixResize b.K b.g (k i) (l i)
      (fun U V => F (rankPairRow b hm (U,V)))
    let Q := disjointPrefixResize b.K b.g (k j) (l j)
      (fun X Y => G (rankPairRow b hm (X,Y)))
    (𝔼 o ∈ centralDisjointOrders b, F ((chainOfOrders o.1).row i)*G ((chainOfOrders o.2).row j)) =
      disjointRankMean b.K b.g b.K b.g (fun U V X Y => P U V*Q X Y) := by
  intro k l P Q
  rw [central_pair_conditioned_first hm hI hO (fun p q =>
    F ((chainOfOrders p).row i)*G ((chainOfOrders q).row j))]
  unfold disjointRankMean
  change _ = 𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
    𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g, P U V*Q X Y
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV =>
    expect_congr rfl fun X hX => expect_congr rfl fun Y hY => ?_
  have hFirst := central_order_fiber_rank_law hm i (by omega) (by omega) hiI hiO U V
    (mem_powersetCard.mp hU).2 (mem_powersetCard.mp hV).2 F
  have hSecond := central_order_fiber_rank_law hm j (by omega) (by omega) hjI hjO X Y
    (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hY).2 G
  simp only [← mul_expect,← expect_mul,hFirst,hSecond]
  rfl

/-- For the private rank tests, the actual continuing pair and the
greedy disjoint pair differ by at most the finite resize error. -/
theorem private_central_joint_rank_comparison :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (i j : ℤ) (hi : i ∈ Icc (-(M : ℤ)) (M : ℤ)) (hj : j ∈ Icc (-(M : ℤ)) (M : ℤ)),
    |(𝔼 o ∈ centralDisjointOrders b, private_rank_mean f i ((chainOfOrders o.1).row i)*
      private_rank_mean f j ((chainOfOrders o.2).row j))-
      groupJoint (privateGroupTests f) (privateGroupTests f) false i j| ≤
      C*(M : ℝ)/min b.K b.g := by
  obtain ⟨K₀,C,hC,H⟩ := disjoint_private_rank_covariance_bound
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀ i j hi hj
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  let k (z : ℤ) := ((b.K : ℤ)+z).toNat
  let l (z : ℤ) := ((b.g : ℤ)-z).toNat
  have hki : (k i : ℤ) = (b.K : ℤ)+i := Int.toNat_of_nonneg (by omega)
  have hli : (l i : ℤ) = (b.g : ℤ)-i := Int.toNat_of_nonneg (by omega)
  have hkj : (k j : ℤ) = (b.K : ℤ)+j := Int.toNat_of_nonneg (by omega)
  have hlj : (l j : ℤ) = (b.g : ℤ)-j := Int.toNat_of_nonneg (by omega)
  let F (U : Row b.m) (V : Row b.N) := private_rank_mean f i (rankPairRow b hm (U,V))
  let G (X : Row b.m) (Y : Row b.N) := private_rank_mean f j (rankPairRow b hm (X,Y))
  have hF (U V) : |F U V| ≤ 1 := by
    have h := private_rank_mean_mem_unit f hf i (rankPairRow b hm (U,V))
    exact abs_le.mpr ⟨le_trans (by norm_num) h.1,h.2⟩
  have hG (X Y) : |G X Y| ≤ 1 := by
    have h := private_rank_mean_mem_unit f hf j (rankPairRow b hm (X,Y))
    exact abs_le.mpr ⟨le_trans (by norm_num) h.1,h.2⟩
  rw [central_private_joint_rank_law hm (by omega) (by omega) i j (private_rank_mean f i)
    (private_rank_mean f j) (by omega) (by omega) (by omega) (by omega)]
  have hGrew := private_group_joint_disjoint_rank_law f hf hm i j hi hj (by omega) (by omega)
  change groupJoint (privateGroupTests f) (privateGroupTests f) false i j = _ at hGrew
  rw [hGrew,← disjoint_rank_mean_overlap_law (by omega : k i ≤ b.m) (by omega : l i ≤ b.N)
    (fun U V X Y => F U V*G X Y)]
  exact H hKM hgM hKi hgi hK₀ i j (abs_le.mpr ⟨hi₁,hi₂⟩) (abs_le.mpr ⟨hj₁,hj₂⟩) F G hF hG

end WindowRanks

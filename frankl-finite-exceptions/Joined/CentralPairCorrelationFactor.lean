module

public import Joined.CentralAggregateMoments
public import Joined.CentralPairConditionalFirst
public import Joined.CentralResidualMoments

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Given their fixed disjoint central rows, the first private
functional factors from every functional of the second continuation.
A test of both central rows can remain in the second factor. -/
theorem central_pair_first_correlation_factor {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (F G : ChainOrders b → Fin f.count → ℝ)
    (A : Row b.m → Row b.N → Row b.m → Row b.N → ℝ) :
    let c (o : ChainOrders b) := (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g)
    let μ (U : Row b.m) (V : Row b.N) := 𝔼 p ∈ centralOrderFiber b U V, ∑ u, f.weight u*F p u
    let ν (X : Row b.m) (Y : Row b.N) := 𝔼 q ∈ centralOrderFiber b X Y, ∑ v, f.weight v*G q v
    centralPairMean f (fun o u v =>
      F o.1 u*(A (c o.1).1 (c o.1).2 (c o.2).1 (c o.2).2-G o.2 v)) =
    𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
      (μ U V)*(𝔼 X ∈ Uᶜ.powersetCard b.K,
        𝔼 Y ∈ Vᶜ.powersetCard b.g, (A U V X Y-ν X Y)) := by
  intro c μ ν
  unfold centralPairMean
  change (𝔼 o ∈ centralDisjointOrders b, ∑ u, ∑ v, f.weight u*f.weight v*
    (F o.1 u*(A (c o.1).1 (c o.1).2 (c o.2).1 (c o.2).2-G o.2 v))) = _
  have hFactor (p q : ChainOrders b) (a : ℝ) :
      (∑ u, ∑ v, f.weight u*f.weight v*(F p u*(a-G q v))) =
        (∑ u, f.weight u*F p u)*(a-∑ v, f.weight v*G q v) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    have he : (∑ v, f.weight v*(a-G q v)) = a-∑ v, f.weight v*G q v := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hf.2.1,one_mul]
    rw [← he,mul_sum]
    exact sum_congr rfl fun v _ => by ring
  let B (p q : ChainOrders b) :=
    (∑ u, f.weight u*F p u) * (A (c p).1 (c p).2 (c q).1 (c q).2-∑ v, f.weight v*G q v)
  calc
    _ = 𝔼 o ∈ centralDisjointOrders b, B o.1 o.2 := expect_congr rfl fun o _ => hFactor _ _ _
    _ = _ := by
      rw [central_pair_conditioned_first hm hI hO B]
      apply expect_congr rfl
      intro U hU
      apply expect_congr rfl
      intro V hV
      rw [mul_expect]
      apply expect_congr rfl
      intro X hX
      rw [mul_expect]
      apply expect_congr rfl
      intro Y hY
      have hX' : X ∈ slice b.m b.K :=
        mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hX).2⟩
      have hY' : Y ∈ slice b.N b.g :=
        mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hY).2⟩
      have hQ := central_order_fiber_nonempty (by omega) (by omega) X Y hX' hY'
      have hA (p : ChainOrders b) (hp : p ∈ centralOrderFiber b U V)
          (q : ChainOrders b) (hq : q ∈ centralOrderFiber b X Y) :
          B p q = (∑ u, f.weight u*F p u)*(A U V X Y-∑ v, f.weight v*G q v) := by
        obtain ⟨hP₁,hP₂⟩ := (mem_filter.mp hp).2
        obtain ⟨hQ₁,hQ₂⟩ := (mem_filter.mp hq).2
        simp only [B,c,hP₁,hP₂,hQ₁,hQ₂]
      have he (p : ChainOrders b) (hp : p ∈ centralOrderFiber b U V) :
          (𝔼 q ∈ centralOrderFiber b X Y, B p q) =
            (∑ u, f.weight u*F p u)*(A U V X Y-ν X Y) := by
        rw [expect_congr rfl (hA p hp),← mul_expect,expect_sub_distrib,expect_const hQ]
      rw [expect_congr rfl he,← expect_mul]

end WindowRanks

module

public import Joined.CentralAggregateMoments
public import Joined.CentralPairConditionalMean
public import Joined.CentralResidualMoments

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The test mean over the actual labelled half-union split. -/
noncomputable def curvatureActualHalfUnion {m N K g : ℕ}
    (w : Row m → Row N → ℝ) (A : Row m) (B : Row N) : ℝ :=
  Last.Lev.realExpect (A.powersetCard K) (fun U =>
    Last.Lev.realExpect (B.powersetCard g) (fun V => w U V+w (A \ U) (B \ V)))

set_option maxHeartbeats 1000000 in
/-- Averaging the actual independent continuations leaves the
centered bracket with zero mean on every central union. -/
theorem curvature_actual_union_zero {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (w H : Row b.m → Row b.N → ℝ) :
    let R (o : ChainOrders b) := (orderedPrefix o.1 b.K, orderedPrefix o.2 b.g)
    let J (A : Row b.m) (B : Row b.N) := curvatureActualHalfUnion (K := b.K) (g := b.g) w A B
    centralPairMean f (fun o _ _ =>
      H ((R o.1).1 ∪ (R o.2).1) ((R o.1).2 ∪ (R o.2).2)*
        (w (R o.1).1 (R o.1).2+w (R o.2).1 (R o.2).2-
          J ((R o.1).1 ∪ (R o.2).1) ((R o.1).2 ∪ (R o.2).2))) = 0 := by
  intro R J
  let G (p q : ChainOrders b) :=
    H ((R p).1 ∪ (R q).1) ((R p).2 ∪ (R q).2)*
      (w (R p).1 (R p).2+w (R q).1 (R q).2-
        J ((R p).1 ∪ (R q).1) ((R p).2 ∪ (R q).2))
  have hCoins (p q : ChainOrders b) :
      (∑ u, ∑ v, f.weight u*f.weight v*G p q) = G p q := by
    have hInner (u : Fin f.count) : (∑ v, f.weight u*f.weight v*G p q) = f.weight u*G p q := by
      simp only [mul_assoc,← mul_sum,← sum_mul,hf.2.1,one_mul]
    rw [sum_congr rfl (fun u _ => hInner u),← sum_mul,hf.2.1,one_mul]
  have hPe : centralPairMean f (fun o _ _ => G o.1 o.2) =
      𝔼 o ∈ centralDisjointOrders b, G o.1 o.2 :=
    expect_congr rfl fun o _ => hCoins o.1 o.2
  change (centralPairMean f (fun o _ _ => G o.1 o.2)) = 0
  rw [hPe,central_pair_conditional_mean hm hI hO G]
  have hCase (A : Row b.m) (hA : A ∈ slice b.m (b.K+b.K))
      (B : Row b.N) (hB : B ∈ slice b.N (b.g+b.g)) :
      (𝔼 U ∈ A.powersetCard b.K, 𝔼 V ∈ B.powersetCard b.g,
        𝔼 p ∈ centralOrderFiber b U V, 𝔼 q ∈ centralOrderFiber b (A \ U) (B \ V), G p q) = 0 := by
    have hAn : (A.powersetCard b.K).Nonempty := powersetCard_nonempty.mpr (by
      rw [(mem_powersetCard.mp hA).2]; omega)
    have hBn : (B.powersetCard b.g).Nonempty := powersetCard_nonempty.mpr (by
      rw [(mem_powersetCard.mp hB).2]; omega)
    have hCell (U : Row b.m) (hU : U ∈ A.powersetCard b.K) (V : Row b.N) (hV : V ∈ B.powersetCard b.g) :
        (𝔼 p ∈ centralOrderFiber b U V, 𝔼 q ∈ centralOrderFiber b (A \ U) (B \ V), G p q) =
          H A B*(w U V+w (A \ U) (B \ V)-J A B) := by
      obtain ⟨hUs,hUk⟩ := mem_powersetCard.mp hU
      obtain ⟨hVs,hVg⟩ := mem_powersetCard.mp hV
      have hU' : U ∈ slice b.m b.K := mem_powersetCard.mpr ⟨subset_univ _,hUk⟩
      have hV' : V ∈ slice b.N b.g := mem_powersetCard.mpr ⟨subset_univ _,hVg⟩
      have hU'' : A \ U ∈ slice b.m b.K := by
        refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
        rw [card_sdiff_of_subset hUs,(mem_powersetCard.mp hA).2,hUk]
        omega
      have hV'' : B \ V ∈ slice b.N b.g := by
        refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
        rw [card_sdiff_of_subset hVs,(mem_powersetCard.mp hB).2,hVg]
        omega
      have hP := central_order_fiber_nonempty (by omega) (by omega) U V hU' hV'
      have hQ := central_order_fiber_nonempty (by omega) (by omega) (A \ U) (B \ V) hU'' hV''
      have he (p : ChainOrders b) (hp : p ∈ centralOrderFiber b U V)
          (q : ChainOrders b) (hq : q ∈ centralOrderFiber b (A \ U) (B \ V)) :
          G p q = H A B*(w U V+w (A \ U) (B \ V)-J A B) := by
        obtain ⟨hp₁,hp₂⟩ := (mem_filter.mp hp).2
        obtain ⟨hq₁,hq₂⟩ := (mem_filter.mp hq).2
        simp only [G,R,hp₁,hp₂,hq₁,hq₂,union_sdiff_of_subset hUs,union_sdiff_of_subset hVs]
      rw [expect_congr rfl (fun p hp => expect_congr rfl (he p hp)),expect_const hQ,expect_const hP]
    rw [expect_congr rfl (fun U hU => expect_congr rfl (hCell U hU))]
    simp only [← mul_expect]
    simp only [expect_sub_distrib,expect_const hAn,expect_const hBn]
    change H A B*(J A B-J A B) = 0
    ring
  rw [expect_congr rfl (fun A hA => expect_congr rfl (hCase A hA))]
  simp

end WindowTree

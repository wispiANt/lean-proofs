module

public import Joined.AggregateExtensionMarginal
public import Joined.ResizeIdealExact

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000

/-- In either part, adjoining a row sampled from the complement is
exactly the uniform containing two-row aggregate law. -/
theorem conditional_central_union_mean {n k : ℕ} (X : Row n) (hX : X.card = k)
    (F : Row n → ℝ) :
    (𝔼 Y ∈ Xᶜ.powersetCard k, F (X ∪ Y)) =
      𝔼 A ∈ (slice n (k+k)).filter (X ⊆ ·), F A := by
  rw [expect_supersets_by_extensions X hX (Nat.le_add_right _ _) F,Nat.add_sub_cancel_left]

/-- Condition on the first central row. For a nonnegative offset the
inside growth gives exact containment, while the outside part is the
shrink of a uniform containing two-row aggregate. -/
theorem conditional_aggregate_positive_resize {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (z : ℤ) (hz : 0 ≤ z) (k l : ℕ)
    (hSize : k+l = a.d+a.d) (hRank : (k : ℤ) = 2*(b.K : ℤ)+z)
    (U : Row b.m) (V : Row b.N) (hU : U.card = b.K) (hV : V.card = b.g)
    (F : Row a.n → ℝ) :
    (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
      𝔼 A ∈ aggregateExtensions b (rankPairRow b hm (U ∪ X,V ∪ Y)) z, F A) =
      𝔼 A ∈ (slice b.m k).filter (U ⊆ ·),
        𝔼 B₀ ∈ (slice b.N (b.g+b.g)).filter (V ⊆ ·), 𝔼 B ∈ B₀.powersetCard l,
          F (rankPairRow b hm (A,B)) := by
  have hFit : b.K+b.K ≤ k := by omega
  simp only [aggregate_extension_rank_coordinates b hm k l z hSize hRank,if_pos hz]
  rw [expect_comm (Uᶜ.powersetCard b.K) (Vᶜ.powersetCard b.g)]
  have hGrow (Y : Row b.N) :
      (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 A ∈ (slice b.m k).filter ((U ∪ X) ⊆ ·),
        𝔼 B ∈ (V ∪ Y).powersetCard l, F (rankPairRow b hm (A,B))) =
        𝔼 A ∈ (slice b.m k).filter (U ⊆ ·),
          𝔼 B ∈ (V ∪ Y).powersetCard l, F (rankPairRow b hm (A,B)) := by
    rw [conditional_central_union_mean U hU (fun W =>
      𝔼 A ∈ (slice b.m k).filter (W ⊆ ·),
        𝔼 B ∈ (V ∪ Y).powersetCard l, F (rankPairRow b hm (A,B)))]
    exact containing_grow_uniform_exact U (by omega) hFit _
  simp only [hGrow]
  rw [expect_comm (Vᶜ.powersetCard b.g)]
  exact expect_congr rfl (fun A _ => conditional_central_union_mean V hV (fun W =>
    𝔼 B ∈ W.powersetCard l, F (rankPairRow b hm (A,B))))

/-- The symmetric conditional law for a negative offset grows the
outside part and shrinks the inside containing aggregate. -/
theorem conditional_aggregate_negative_resize {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (z : ℤ) (hz : z < 0) (k l : ℕ)
    (hSize : k+l = a.d+a.d) (hRank : (k : ℤ) = 2*(b.K : ℤ)+z) (hFit : b.g+b.g ≤ l)
    (U : Row b.m) (V : Row b.N) (hU : U.card = b.K) (hV : V.card = b.g)
    (F : Row a.n → ℝ) :
    (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
      𝔼 A ∈ aggregateExtensions b (rankPairRow b hm (U ∪ X,V ∪ Y)) z, F A) =
      𝔼 B ∈ (slice b.N l).filter (V ⊆ ·),
        𝔼 A₀ ∈ (slice b.m (b.K+b.K)).filter (U ⊆ ·), 𝔼 A ∈ A₀.powersetCard k,
          F (rankPairRow b hm (A,B)) := by
  simp only [aggregate_extension_rank_coordinates b hm k l z hSize hRank,if_neg (not_le.mpr hz)]
  have hGrow (X : Row b.m) :
      (𝔼 Y ∈ Vᶜ.powersetCard b.g, 𝔼 A ∈ (U ∪ X).powersetCard k,
        𝔼 B ∈ (slice b.N l).filter ((V ∪ Y) ⊆ ·), F (rankPairRow b hm (A,B))) =
        𝔼 B ∈ (slice b.N l).filter (V ⊆ ·),
          𝔼 A ∈ (U ∪ X).powersetCard k, F (rankPairRow b hm (A,B)) := by
    simp_rw [expect_comm ((U ∪ X).powersetCard k)]
    rw [conditional_central_union_mean V hV (fun W =>
      𝔼 B ∈ (slice b.N l).filter (W ⊆ ·),
        𝔼 A ∈ (U ∪ X).powersetCard k, F (rankPairRow b hm (A,B)))]
    exact containing_grow_uniform_exact V (by omega) hFit _
  simp only [hGrow]
  rw [expect_comm (Uᶜ.powersetCard b.K)]
  exact expect_congr rfl (fun B _ => conditional_central_union_mean U hU (fun W =>
    𝔼 A ∈ W.powersetCard k, F (rankPairRow b hm (A,B))))

end WindowRanks

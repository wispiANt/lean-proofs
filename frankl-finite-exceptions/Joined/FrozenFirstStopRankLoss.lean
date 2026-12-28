module

public import Joined.AggregateRemainderBySplit
public import Joined.CentralResidualMoments
public import Joined.PrefixConditionalProjection

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- At a fixed rank, the weighted first-stop loss on the frozen
aggregate disintegrates as a uniform split and its conditional
first-stop kernel. The discrepancy test may depend on both parts
of the selected row. -/
theorem frozen_first_stop_rank_loss_disintegration {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (A : Row b.m) (B : Row b.N)
    (hA : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ A.card)
    (hB : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ B.card)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) (hi₀ : 0 ≤ (b.K : ℤ)+i)
    (hi₁ : 0 < (b.g : ℤ)-i)
    (hRoomI : ((b.K : ℤ)+i).toNat < ((rankPairRow b hm (A,B)) ∩ initialSegment a.n b.m).card)
    (hRoomO : ((b.g : ℤ)-i).toNat ≤ ((rankPairRow b hm (A,B)) \ initialSegment a.n b.m).card)
    (d : Row a.n → ℝ) :
    let I := initialSegment a.n b.m
    let S := rankPairRow b hm (A,B)
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let E := ((S ∩ I).orderEmbOfFin rfl).toEmbedding
    let F := ((S \ I).orderEmbOfFin rfl).toEmbedding
    (𝔼 o : AggregateOrders I S, ∑ u, f.weight u*
      (if aggregateFullFirstStopRank f S (o,u) = i then d (aggregatePrefix b S o i) else 0)) =
    𝔼 U ∈ slice (S ∩ I).card k, 𝔼 V ∈ slice (S \ I).card l,
      (𝔼 x ∈ Uᶜ, 𝔼 y ∈ V,
        (private_rank_mean f i (U.map E ∪ V.map F) -
          private_rank_mean f (i+1) ((insert x U).map E ∪ (V.erase y).map F)))*
      d (U.map E ∪ V.map F) := by
  classical
  intro I S k l E F
  rw [ordered_prefix_pair_conditioned_mean k l hRoomI.le hRoomO]
  apply expect_congr rfl
  intro U hU
  apply expect_congr rfl
  intro V hV
  let T := univ.filter (fun o : AggregateOrders I S =>
    orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V)
  obtain ⟨e,he⟩ := uniform_prefix_exists hRoomI.le U hU
  obtain ⟨p,hp⟩ := uniform_prefix_exists hRoomO V hV
  have hRow (o : AggregateOrders I S) (ho : o ∈ T) : aggregatePrefix b S o i = U.map E ∪ V.map F := by
    have h := (mem_filter.mp ho).2
    unfold aggregatePrefix aggregateSegment
    rw [frozen_ordered_segment_prefix,frozen_ordered_segment_prefix]
    change (orderedPrefix o.1 k).map E ∪ (orderedPrefix o.2 l).map F = _
    rw [h.1,h.2]
  have hTerm (o : AggregateOrders I S) (ho : o ∈ T) :
      (∑ u, f.weight u*(if aggregateFullFirstStopRank f S (o,u) = i
        then d (aggregatePrefix b S o i) else 0)) =
      (∑ u, f.weight u*(if aggregateFullFirstStopRank f S (o,u) = i then (1 : ℝ) else 0))*
        d (U.map E ∪ V.map F) := by
    rw [hRow o ho,sum_mul]
    exact sum_congr rfl (fun _ _ => by split_ifs <;> ring)
  have H := aggregate_full_stop_conditional_mass f hf hm A B hA hB i hi hi₀ hi₁ hRoomI hRoomO (e,p)
  change (𝔼 o ∈ univ.filter (fun o : AggregateOrders I S =>
    orderedPrefix o.1 k = orderedPrefix e k ∧ orderedPrefix o.2 l = orderedPrefix p l),
      ∑ u, f.weight u*(if aggregateFullFirstStopRank f S (o,u) = i then (1 : ℝ) else 0)) =
    𝔼 x ∈ (orderedPrefix e k)ᶜ, 𝔼 y ∈ orderedPrefix p l,
      (private_rank_mean f i ((orderedPrefix e k).map E ∪ (orderedPrefix p l).map F) -
        private_rank_mean f (i+1)
          ((insert x (orderedPrefix e k)).map E ∪ ((orderedPrefix p l).erase y).map F)) at H
  rw [he,hp] at H
  rw [expect_congr (s := T) rfl hTerm,← expect_mul,H]

end WindowRanks

module

public import Joined.AggregateCoordinateEmbedding
public import Joined.FrozenFirstStopRankLoss

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem map_expectation' {α β : Type*} (p : α ↪ β) (S : Finset α) (F : β → ℝ) :
    (𝔼 x ∈ S.map p, F x) = 𝔼 x ∈ S, F (p x) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]

/-- The first-stop kernel on a frozen aggregate uses precisely the
unused part of the ambient aggregate, with the same outside deletion
law as the original chain step. -/
theorem frozen_first_stop_ambient_disintegration {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (A : Row b.m) (B : Row b.N)
    (hA : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ A.card)
    (hB : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ B.card)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) (hi₀ : 0 ≤ (b.K : ℤ)+i)
    (hi₁ : 0 < (b.g : ℤ)-i)
    (hRoomI : ((b.K : ℤ)+i).toNat < A.card)
    (hRoomO : ((b.g : ℤ)-i).toNat ≤ B.card)
    (d : Row a.n → ℝ) :
    let I := initialSegment a.n b.m
    let S := rankPairRow b hm (A,B)
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    (𝔼 o : AggregateOrders I S, ∑ u, f.weight u*
      (if aggregateFullFirstStopRank f S (o,u) = i then d (aggregatePrefix b S o i) else 0)) =
    𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      (𝔼 x ∈ A \ U, 𝔼 y ∈ V,
        (private_rank_mean f i (rankPairRow b hm (U,V)) -
          private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y))))*
      d (rankPairRow b hm (U,V)) := by
  classical
  intro I S k l
  have hI : (S ∩ I).card = A.card := by
    dsimp only [S,I]
    rw [rankPairRow_inside,card_map]
  have hO : (S \ I).card = B.card := by
    dsimp only [S,I]
    rw [rankPairRow_outside,card_map]
  let E := ((S ∩ I).orderEmbOfFin rfl).toEmbedding
  let F := ((S \ I).orderEmbOfFin rfl).toEmbedding
  obtain ⟨p,q,hp,hq,hPE,hQF⟩ := aggregate_coordinate_embeddings b hm A B
  change p.trans (rankPairInside b hm) = E at hPE
  change q.trans (rankPairOutside b hm) = F at hQF
  have hRow (X : Row (S ∩ I).card) (Y : Row (S \ I).card) :
      X.map E ∪ Y.map F = rankPairRow b hm (X.map p,Y.map q) := by
    change X.map E ∪ Y.map F =
      (X.map p).map (rankPairInside b hm) ∪ (Y.map q).map (rankPairOutside b hm)
    rw [← hPE,← hQF,← map_map,← map_map]
  let K (U : Row b.m) (V : Row b.N) :=
    (𝔼 x ∈ A \ U, 𝔼 y ∈ V,
      (private_rank_mean f i (rankPairRow b hm (U,V)) -
        private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y))))*
    d (rankPairRow b hm (U,V))
  rw [frozen_first_stop_rank_loss_disintegration f hf hm A B hA hB i hi hi₀ hi₁
    (by rwa [hI]) (by rwa [hO]) d]
  have hKernel (X : Row (S ∩ I).card) (Y : Row (S \ I).card) :
      (𝔼 x ∈ Xᶜ, 𝔼 y ∈ Y,
        (private_rank_mean f i (X.map E ∪ Y.map F) -
          private_rank_mean f (i+1) ((insert x X).map E ∪ (Y.erase y).map F)))*
        d (X.map E ∪ Y.map F) = K (X.map p) (Y.map q) := by
    simp only [hRow]
    unfold K
    have hXP : A \ X.map p = (univ.map p) \ X.map p := by rw [hp]
    rw [hXP,mapped_unused_expectation_finset]
    have hY (x : Fin (S ∩ I).card) :
        (𝔼 y ∈ Y.map q,
          (private_rank_mean f i (rankPairRow b hm (X.map p,Y.map q))-
            private_rank_mean f (i+1) (rankPairRow b hm (insert (p x) (X.map p),(Y.map q).erase y)))) =
        𝔼 y ∈ Y, (private_rank_mean f i (rankPairRow b hm (X.map p,Y.map q))-
          private_rank_mean f (i+1) (rankPairRow b hm ((insert x X).map p,(Y.erase y).map q))) := by
      rw [map_expectation']
      simp only [map_insert,map_erase]
      rfl
    simp only [hY]
    rfl
  change (𝔼 X ∈ slice (S ∩ I).card k, 𝔼 Y ∈ slice (S \ I).card l, _) =
    𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, K U V
  rw [expect_congr (s := slice (S ∩ I).card k) rfl (fun X _ =>
    expect_congr (s := slice (S \ I).card l) rfl (fun Y _ => hKernel X Y))]
  have hP (X : Row (S ∩ I).card) :
      (𝔼 Y ∈ slice (S \ I).card l, K (X.map p) (Y.map q)) =
      𝔼 V ∈ B.powersetCard l, K (X.map p) V := by
    change (𝔼 Y ∈ (univ : Row (S \ I).card).powersetCard l, K (X.map p) (Y.map q)) = _
    rw [← mapped_subset_expectation_finset q univ l (K (X.map p)),hq]
  rw [expect_congr rfl (fun X _ => hP X)]
  change (𝔼 X ∈ (univ : Row (S ∩ I).card).powersetCard k,
    𝔼 V ∈ B.powersetCard l, K (X.map p) V) = _
  rw [← mapped_subset_expectation_finset p univ k (fun U => 𝔼 V ∈ B.powersetCard l, K U V),hp]

end WindowRanks

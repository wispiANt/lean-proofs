module

public import Joined.FrozenFullFirstStopLoss
public import Joined.OrderPrefixTransitions
public import Joined.PrivateFirstStopMass

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem frozen_ordered_segment_prefix {n m : ℕ} (e : Fin n ↪ Fin m)
    (q : Equiv.Perm (Fin n)) (k : ℕ) :
    orderedSegment e q 0 k = (orderedPrefix q k).map e := by
  simp only [orderedSegment,orderedPrefix,zero_le,true_and,zero_add,← map_map]
  congr 1
  ext x
  simp only [mem_map_equiv,mem_filter,mem_univ,true_and]

/-- The next split of a frozen aggregate, conditioned on the current
split, uses a uniform unused inside label of the aggregate and a
uniform used outside label. -/
theorem frozen_split_forward_step {n m k l : ℕ}
    (hk : k < n) (hl₀ : 0 < l) (hl : l ≤ m)
    (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m))
    (G : Row n → Row m → ℝ) :
    let U := orderedPrefix p k
    let V := orderedPrefix q l
    (𝔼 o ∈ univ.filter (fun o : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) =>
      orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V),
      G (orderedPrefix o.1 (k+1)) (orderedPrefix o.2 (l-1))) =
    𝔼 x ∈ Uᶜ, 𝔼 y ∈ V, G (insert x U) (V.erase y) := by
  classical
  intro U V
  let S := univ.filter (fun e : Equiv.Perm (Fin n) => orderedPrefix e k = U)
  let T := univ.filter (fun e : Equiv.Perm (Fin m) => orderedPrefix e l = V)
  have he : (univ.filter (fun o : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) =>
      orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V)) = S ×ˢ T := by
    ext o
    simp [S,T]
  rw [he,expect_product]
  have H (e : Equiv.Perm (Fin n)) :
      (𝔼 f ∈ T, G (orderedPrefix e (k+1)) (orderedPrefix f (l-1))) =
        𝔼 y ∈ V, G (orderedPrefix e (k+1)) (V.erase y) :=
    ordered_prefix_deletion_law hl₀ hl q (G (orderedPrefix e (k+1)))
  rw [expect_congr rfl (fun e _ => H e)]
  exact ordered_prefix_addition_law hk p (fun U' => 𝔼 y ∈ V, G U' (V.erase y))

private theorem frozen_first_stop_mass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (A : Row b.m) (B : Row b.N)
    (hA : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ A.card)
    (hB : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ B.card)
    (o : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (A,B)))
    (i : ℤ) (hi : -(M : ℤ) ≤ i) :
    let S := rankPairRow b hm (A,B)
    (∑ u, f.weight u*(if aggregateFullFirstStopRank f S (o,u) = i then (1 : ℝ) else 0)) =
      private_rank_mean f i (aggregatePrefix b S o i) -
        private_rank_mean f (i+1) (aggregatePrefix b S o (i+1)) := by
  classical
  intro S
  have h (u : Fin f.count) (j : ℤ) (hj : -(M : ℤ) ≤ j) :
      (j ≤ aggregateFullFirstStopRank f S (o,u)) ↔
        f.test u j (aggregatePrefix b S o j) = true := by
    rcases hf.2.2 u with ⟨_,_,_,_,_,_,hL,_,_,hBottom,hAbove,_⟩
    have hCut := clippedCutoff_bounds (-(M : ℤ)) L hL
      (fun r => f.test u r (aggregatePrefix b S o r) = true)
    by_cases hBot : j = -(M : ℤ)
    · subst j
      have hPass : f.test u (-(M : ℤ)) (aggregatePrefix b S o (-(M : ℤ))) = true := by
        specialize hBottom (aggregatePrefix b S o (-(M : ℤ)))
        by_contra hNo
        simp [hNo] at hBottom
      exact iff_of_true hCut.1 hPass
    · by_cases hR : j ≤ L
      · have H := frozen_full_stop_agrees f hf hm A B hA hB (o,u) j (mem_Icc.mpr ⟨hj,hR⟩)
        exact (by simpa only [hBot,false_or] using H.symm)
      · have hNo : ¬ j ≤ aggregateFullFirstStopRank f S (o,u) :=
          fun hh => hR (hh.trans hCut.2)
        have hFalse : ¬ f.test u j (aggregatePrefix b S o j) = true := by
          intro ht
          have hZero := hAbove j (lt_of_not_ge hR) (aggregatePrefix b S o j)
          simp [ht] at hZero
        exact iff_of_false hNo hFalse
  rw [private_rank_mean,private_rank_mean,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  simp only [← h u i hi,← h u (i+1) (by omega),← mul_sub]
  split_ifs <;> try ring <;> omega

open Classical in
/-- The first-stop mass conditional on a frozen split averages the next
label over the unused inside portion of the same aggregate. -/
theorem aggregate_full_stop_conditional_mass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (A : Row b.m) (B : Row b.N)
    (hA : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ A.card)
    (hB : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ B.card)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) (hi₀ : 0 ≤ (b.K : ℤ)+i)
    (hi₁ : 0 < (b.g : ℤ)-i)
    (hRoomI : ((b.K : ℤ)+i).toNat < ((rankPairRow b hm (A,B)) ∩ initialSegment a.n b.m).card)
    (hRoomO : ((b.g : ℤ)-i).toNat ≤ ((rankPairRow b hm (A,B)) \ initialSegment a.n b.m).card)
    (e : AggregateOrders (initialSegment a.n b.m) (rankPairRow b hm (A,B))) :
    let I := initialSegment a.n b.m
    let S := rankPairRow b hm (A,B)
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let U := orderedPrefix e.1 k
    let V := orderedPrefix e.2 l
    let E := ((S ∩ I).orderEmbOfFin rfl).toEmbedding
    let F := ((S \ I).orderEmbOfFin rfl).toEmbedding
    (𝔼 o ∈ univ.filter (fun o : AggregateOrders I S => orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V),
      ∑ u, f.weight u*(if aggregateFullFirstStopRank f S (o,u) = i then (1 : ℝ) else 0)) =
    𝔼 x ∈ Uᶜ, 𝔼 y ∈ V,
      (private_rank_mean f i (U.map E ∪ V.map F) -
        private_rank_mean f (i+1) ((insert x U).map E ∪ (V.erase y).map F)) := by
  classical
  intro I S k l U V E F
  let D := univ.filter (fun o : AggregateOrders I S =>
    orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V)
  have hD : D.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  have hK : ((b.K : ℤ)+(i+1)).toNat = k+1 := by omega
  have hL : ((b.g : ℤ)-(i+1)).toNat = l-1 := by omega
  have hPrefix (o : AggregateOrders I S) (j : ℤ) :
      aggregatePrefix b S o j =
      (orderedPrefix o.1 ((b.K : ℤ)+j).toNat).map E ∪
        (orderedPrefix o.2 ((b.g : ℤ)-j).toNat).map F := by
    unfold aggregatePrefix aggregateSegment
    rw [frozen_ordered_segment_prefix,frozen_ordered_segment_prefix]
  have hAt (o : AggregateOrders I S) (ho : o ∈ D) :=
    (mem_filter.mp ho).2
  have hMass (o : AggregateOrders I S) (ho : o ∈ D) :
      (∑ u, f.weight u*(if aggregateFullFirstStopRank f S (o,u) = i then (1 : ℝ) else 0)) =
      private_rank_mean f i (U.map E ∪ V.map F) -
      private_rank_mean f (i+1)
        ((orderedPrefix o.1 (k+1)).map E ∪ (orderedPrefix o.2 (l-1)).map F) := by
    rw [frozen_first_stop_mass f hf hm A B hA hB o i hi,hPrefix,hPrefix,hK,hL]
    change private_rank_mean f i ((orderedPrefix o.1 k).map E ∪ (orderedPrefix o.2 l).map F) - _ = _
    rw [(hAt o ho).1,(hAt o ho).2]
  rw [expect_congr (s := D) rfl hMass,expect_sub_distrib,expect_const hD,
    frozen_split_forward_step hRoomI (show 0 < l by omega) hRoomO e.1 e.2
      (fun X Y => private_rank_mean f (i+1) (X.map E ∪ Y.map F))]
  have hU : Uᶜ.Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin]
    change 0 < (S ∩ I).card-(orderedPrefix e.1 k).card
    have hk : k < (S ∩ I).card := hRoomI
    have hC : (orderedPrefix e.1 k).card = k := prefix_permutation_card e.1 hk.le
    rw [hC]
    omega
  have hV : V.Nonempty := by
    rw [← card_pos]
    change 0 < (orderedPrefix e.2 l).card
    have hC : (orderedPrefix e.2 l).card = l := prefix_permutation_card e.2 hRoomO
    rw [hC]
    omega
  simp only [expect_sub_distrib,expect_const hU,expect_const hV]
  rfl

end WindowRanks

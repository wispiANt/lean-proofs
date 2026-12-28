module

public import Joined.ChainInsertion
public import Joined.FrozenAggregateGreedy
public import Joined.GroupOrderStationarity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem rank_pair_inside_eq {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    rankPairInside b hm = insideLabel hm := by
  apply Function.Embedding.ext
  intro i
  exact (congrFun (orderEmbOfFin_unique (card_initialSegment hm)
    (fun j => by
      simp only [initialSegment,mem_filter,mem_univ,true_and]
      exact j.isLt) (fun _ _ h => h)) i).symm

theorem rank_pair_outside_eq {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    rankPairOutside b hm = outsideLabel hm := by
  apply Function.Embedding.ext
  intro i
  have hC : ((initialSegment a.n b.m)ᶜ).card = b.N := by
    rw [card_compl,Fintype.card_fin,card_initialSegment hm]
    rfl
  exact (congrFun (orderEmbOfFin_unique hC (fun j => by
      simp only [mem_compl,initialSegment,mem_filter,mem_univ,true_and,not_lt]
      change b.m ≤ b.m+j.val
      omega)
    (fun _ _ h => Nat.add_lt_add_left h _)) i).symm

private theorem ordered_segment_prefix {m n : ℕ} (e : Fin m ↪ Fin n)
    (π : Equiv.Perm (Fin m)) (k : ℕ) :
    orderedSegment e π 0 k = (orderedPrefix π k).map e := by
  simp only [orderedSegment,orderedPrefix,zero_le,true_and,zero_add,← map_map]
  congr 1
  ext x
  simp only [mem_map_equiv,mem_filter,mem_univ,true_and]

/-- Reading one group from the front is the chain-row experiment of
the private rank tests. -/
theorem private_ordered_prefix_row {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (π : ChainOrders b) (j : ℤ) :
    orderedSegment (rankPairInside b hm) π.1 0 ((b.K : ℤ)+j).toNat ∪
      orderedSegment (rankPairOutside b hm) π.2 0 ((b.g : ℤ)-j).toNat =
        (chainOfOrders π).row j := by
  rw [chain_row_prefix hm,rank_pair_inside_eq,rank_pair_outside_eq,
    ordered_segment_prefix,ordered_segment_prefix]

theorem private_rank_test_nest {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (u : Fin f.count) (π : ChainOrders b) (i j : ℤ)
    (hi : -(M : ℤ) ≤ i) (hij : i ≤ j) (hj : j ≤ L)
    (h : f.test u j ((chainOfOrders π).row j) = true) :
    f.test u i ((chainOfOrders π).row i) = true := by
  have hTests := hf.2.2 u
  have hL : L ≤ M := hTests.2.2.2.2.2.2.2.1
  have hStep := hTests.2.2.2.2.2.2.2.2.2.2.2
  have hMono (k : ℕ) : i+(k : ℤ) ≤ L →
      f.test u (i+(k : ℤ)) ((chainOfOrders π).row (i+(k : ℤ))) = true →
        f.test u i ((chainOfOrders π).row i) = true := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hLast hPass
      have he : i+((k+1 : ℕ) : ℤ) = i+(k : ℤ)+1 := by push_cast; ring
      rw [he] at hPass
      have H := hStep (chainOfOrders π) (i+(k : ℤ)) (by omega) (by omega)
      dsimp only at H
      rw [hPass,if_pos rfl] at H
      apply ih (by omega)
      by_contra hn
      rw [if_neg hn] at H
      norm_num at H
  have he : i+((j-i).toNat : ℤ) = j := by omega
  exact hMono (j-i).toNat (by rwa [he]) (by rwa [he])

/-- Every delayed reading of a private test is nested when the two
orders have room for the full clip after the chosen starting positions. -/
theorem private_ordered_segment_nest {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hM : 2*(b.K+M) ≤ b.m) (hN : 2*(b.g+M) ≤ b.N)
    (u : Fin f.count) (π : ChainOrders b) (s i j : ℤ)
    (hs : s ∈ Icc (-(M : ℤ)) L) (hi : -(M : ℤ) ≤ i)
    (hij : i ≤ j) (hj : j ≤ L)
    (h : f.test u j
      (orderedSegment (rankPairInside b hm) π.1 ((b.K : ℤ)+s).toNat ((b.K : ℤ)+j).toNat ∪
       orderedSegment (rankPairOutside b hm) π.2 ((b.g : ℤ)-s).toNat ((b.g : ℤ)-j).toNat) = true) :
    f.test u i
      (orderedSegment (rankPairInside b hm) π.1 ((b.K : ℤ)+s).toNat ((b.K : ℤ)+i).toNat ∪
       orderedSegment (rankPairOutside b hm) π.2 ((b.g : ℤ)-s).toNat ((b.g : ℤ)-i).toNat) = true := by
  have hTests := hf.2.2 u
  have hL : L ≤ M := hTests.2.2.2.2.2.2.2.1
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
  obtain ⟨E,hE⟩ := order_shift_segment (rankPairInside b hm) ((b.K : ℤ)+s).toNat (by omega)
  obtain ⟨F,hF⟩ := order_shift_segment (rankPairOutside b hm) ((b.g : ℤ)-s).toNat (by omega)
  rw [hE π.1 _ (by omega),hF π.2 _ (by omega),private_ordered_prefix_row b hm (E π.1,F π.2)] at h ⊢
  exact private_rank_test_nest f hf u (E π.1,F π.2) i j hi hij hj h

open Classical in
/-- The greedy two-row cutoff and the actual aggregate field have the same
tail probability on the entire feasible clip with independent private
choices. The two order parts are independent uniform permutations. -/
theorem aggregate_trial_greedy_survival {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hM : 2*(b.K+M) ≤ b.m) (hN : 2*(b.g+M) ≤ b.N)
    (z : ℤ) (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (hsize : (2*(b.K : ℤ)+z).toNat+(2*(b.g : ℤ)-z).toNat = a.d+a.d) :
    (𝔼 A ∈ aggregateRank b z, aggregateTrialPass f z A) =
    ∑ u, ∑ v, f.weight u*f.weight v *
      (𝔼 π : ChainOrders b,
        if z ≤ greedyOrderCutoffSum
          (π.1.toEmbedding.trans (rankPairInside b hm))
          (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L
          (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
          (fun j X => f.test v j X = true)
        then (1 : ℝ) else 0) := by
  classical
  simp only [aggregate_trial_private_average,expect_sum_comm,← mul_expect]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply congrArg (fun x : ℝ => f.weight u*f.weight v*x)
  have hTests := hf.2.2 v
  rcases hTests with ⟨_,_,hK,_,hg,_,_,hL,_,hBottom,_,_⟩
  have hB (X : Row a.n) : f.test v (-(M : ℤ)) X = true := by
    specialize hBottom X
    by_contra h
    simp [h] at hBottom
  apply aggregate_greedy_marginal b hm _ _ z hz₁ hz₂ hK (by omega) (by omega)
    (by omega) hsize (fun _ => Or.inl rfl) hB
  · intro π i j hi hij hj h
    rw [private_ordered_prefix_row] at h ⊢
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (private_rank_test_nest f hf u π i j hi hij hj h)
  · intro π s hs i j hi hij hj h
    exact private_ordered_segment_nest f hf hm hM hN v π s i j hs hi hij hj h

end WindowRanks

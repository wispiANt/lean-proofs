module

public import Joined.FrozenFirstStopAmbient
public import Joined.FrozenFirstStopLossSum
public import Joined.PairRankPhysicalRoom
public import Joined.RankPairDifference

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Continue the single-row test by the deterministic passing bit
outside the private clip, as in the frozen experiment. -/
noncomputable def privateRankContinued {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (j : ℤ) (X : Row a.n) : ℝ :=
  if j ≤ -(M : ℤ) then 1 else if L < j then 0 else private_rank_mean f j X

/-- The conditional first-stop error after replacing its next label by
a uniform inside label from the second row of the frozen aggregate. -/
noncomputable def pairFrozenReplacementCost {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (z i : ℤ) (A : Row b.m) (B : Row b.N) : ℝ :=
  Last.Lev.realExpect (A.powersetCard ((b.K : ℤ)+i).toNat) (fun U =>
    Last.Lev.realExpect (B.powersetCard ((b.g : ℤ)-i).toNat) (fun V =>
      (Last.Lev.realExpect (A \ U) (fun x => Last.Lev.realExpect V (fun y =>
        private_rank_mean f i (rankPairRow b hm (U,V)) -
          private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y))))) *
      |aggregateTrialPass f z (rankPairRow b hm (A,B)) -
        privateRankContinued f (z-i) (rankPairRow b hm (A \ U,B \ V))|))

/-- Summing replacements over all first-row cutoffs costs at most
twice the variance of the actual frozen aggregate trial. -/
theorem pair_frozen_replacement_budget {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ M)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (z : ℤ) (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (A : Row b.m) (B : Row b.N)
    (hA : A.card = (2*(b.K : ℤ)+z).toNat) (hB : B.card = (2*(b.g : ℤ)-z).toNat) :
    let H := aggregateTrialPass f z (rankPairRow b hm (A,B))
    (∑ i ∈ Icc (-(M : ℤ)) L, pairFrozenReplacementCost f hm z i A B) ≤ 2*H*(1-H) := by
  classical
  intro H
  let I := initialSegment a.n b.m
  let S := rankPairRow b hm (A,B)
  let k (i : ℤ) := ((b.K : ℤ)+i).toNat
  let l (i : ℤ) := ((b.g : ℤ)-i).toNat
  let k' (i : ℤ) := ((b.K : ℤ)+(z-i)).toNat
  let l' (i : ℤ) := ((b.g : ℤ)-(z-i)).toNat
  have hZ : z ∈ Icc (-2*(M : ℤ)) (2*(M : ℤ)) := mem_Icc.mpr ⟨hz₁,by omega⟩
  have hSize (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) L) :
      k i+k' i = A.card ∧ l i+l' i = B.card ∧ k i < A.card ∧ l i ≤ B.card := by
    have h := pair_rank_physical_room b M hKM hgM hKi hgi i z
      (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hHi⟩) hZ
    dsimp only at h
    have h₁ : k i+k' i = A.card := h.2.2.1.trans hA.symm
    have h₂ : l i+l' i = B.card := h.2.2.2.1.trans hB.symm
    have hp : 2 ≤ k' i := h.2.2.2.2.2.2.1
    exact ⟨h₁,h₂,by omega,by omega⟩
  have hCardI : (S ∩ I).card = A.card := by dsimp only [S,I]; rw [rankPairRow_inside,card_map]
  have hCardO : (S \ I).card = B.card := by dsimp only [S,I]; rw [rankPairRow_outside,card_map]
  have hRoomA (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) L) : k i ≤ A.card := (hSize i hi).2.2.1.le
  have hRoomB (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) L) : l i ≤ B.card := (hSize i hi).2.2.2
  have H0 := frozen_full_first_stop_loss_sum f hf hm z hz₁ hz₂ hLo A B hRoomA hRoomB
  dsimp only at H0
  have hCost (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) L) :
      (𝔼 o : AggregateOrders I S, ∑ u, f.weight u*
        (if aggregateFullFirstStopRank f S (o,u) = i then
          |H-(∑ v, f.weight v*(if aggregateFullRemainderBit f z S i (o,u) v = true then 1 else 0))|
          else 0)) =
      pairFrozenReplacementCost f hm z i A B := by
    have hI₀ : 0 ≤ (b.K : ℤ)+i := by have := mem_Icc.mp hi; omega
    have hO₀ : 0 < (b.g : ℤ)-i := by have := mem_Icc.mp hi; omega
    have hC (o : AggregateOrders I S) (u : Fin f.count) :
        (∑ v, f.weight v*(if aggregateFullRemainderBit f z S i (o,u) v = true then 1 else 0)) =
        privateRankContinued f (z-i) (S \ aggregatePrefix b S o i) :=
      aggregate_full_remainder_mean_by_split f hf S o u z i
        ((hSize i hi).1.trans hCardI.symm) ((hSize i hi).2.1.trans hCardO.symm)
    simp only [hC]
    rw [frozen_first_stop_ambient_disintegration f hf hm A B hRoomA hRoomB i
      (mem_Icc.mp hi).1 hI₀ hO₀ (hSize i hi).2.2.1 (hSize i hi).2.2.2
      (fun X => |H-privateRankContinued f (z-i) (S \ X)|)]
    unfold pairFrozenReplacementCost
    simp only [S,rank_pair_row_difference]
    rfl
  rw [sum_congr rfl (fun i hi => hCost i hi)] at H0
  exact H0

end WindowRanks

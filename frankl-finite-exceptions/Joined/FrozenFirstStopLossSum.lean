module

public import Joined.AggregateRemainderBySplit
public import Joined.FrozenFirstStopRankLoss

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The full first-stop discrepancy is the sum over the entire row
clip, with the original conditional order and private laws. -/
theorem frozen_full_first_stop_loss_sum {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (z : ℤ)
    (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L) (hL : -(M : ℤ) ≤ L)
    (U : Row b.m) (V : Row b.N)
    (hU : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.K : ℤ)+i).toNat ≤ U.card)
    (hV : ∀ i ∈ Icc (-(M : ℤ)) L, ((b.g : ℤ)-i).toNat ≤ V.card) :
    let A := rankPairRow b hm (U,V)
    let s := aggregateFullFirstStopRank f A
    let H := aggregateTrialPass f z A
    (∑ i ∈ Icc (-(M : ℤ)) L, 𝔼 o : AggregateOrders (initialSegment a.n b.m) A,
      ∑ u, f.weight u*(if s (o,u) = i then
        |H-(∑ v, f.weight v*(if aggregateFullRemainderBit f z A i (o,u) v = true then 1 else 0))|
        else 0)) ≤ 2*H*(1-H) := by
  classical
  intro A s H
  let J := univ.image s
  let I := Icc (-(M : ℤ)) L
  let Ω := AggregateOrders (initialSegment a.n b.m) A
  let W (i : ℤ) (x : Ω × Fin f.count) :=
    if s x = i then aggregateFirstStopWeight f A x*
      |H-(∑ v, f.weight v*(if aggregateFullRemainderBit f z A i x v = true then 1 else 0))| else 0
  have hJ : J ⊆ I := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr (clippedCutoff_bounds _ _ hL _)
  have hZero (i : ℤ) (_ : i ∈ I) (hi : i ∉ J) : (∑ x, W i x) = 0 := by
    exact sum_eq_zero fun x _ => if_neg (fun e => hi (mem_image.mpr ⟨x,mem_univ _,e⟩))
  have hRewrite (i : ℤ) :
      (𝔼 o : Ω, ∑ u, f.weight u*(if s (o,u) = i then
        |H-(∑ v, f.weight v*(if aggregateFullRemainderBit f z A i (o,u) v = true then 1 else 0))|
        else 0)) = ∑ x, W i x := by
    rw [Fintype.sum_prod_type,expect_eq_sum_div_card,sum_div]
    simp only [W,aggregateFirstStopWeight,sum_div,card_univ]
    exact sum_congr rfl fun o _ => sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [sum_congr rfl (fun i _ => hRewrite i),← sum_subset hJ hZero]
  exact aggregate_full_first_stop_discrepancy f hf hm z hz₁ hz₂ U V hU hV

end WindowRanks

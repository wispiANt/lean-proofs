module

public import Joined.FrozenFirstStopTransition
public import Joined.PairProjectionFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The final segment of an ordered population is the complement of
the preceding prefix, transported through the population embedding. -/
theorem ordered_segment_suffix {n m : ℕ} (e : Fin n ↪ Fin m) (o : Equiv.Perm (Fin n))
    (s l : ℕ) (h : s+l = n) :
    orderedSegment e o s l = ((orderedPrefix o s)ᶜ).map e := by
  have H : (univ.filter fun x : Fin n => s ≤ x.val ∧ x.val < s+l).map o.toEmbedding =
      (orderedPrefix o s)ᶜ := by
    ext x
    simp only [mem_map_equiv,mem_filter,mem_univ,true_and,mem_compl,orderedPrefix,not_lt,h]
    exact and_iff_left (o.symm x).isLt
  rw [orderedSegment,← map_map,H]

/-- On feasible split ranks the second row read in the frozen order is
exactly the complement of the first row within that aggregate. -/
theorem aggregate_remainder_complement {a : Parameters} {b : Split a}
    (S : Row a.n) (o : AggregateOrders (initialSegment a.n b.m) S) (i j : ℤ)
    (hk : ((b.K : ℤ)+i).toNat+((b.K : ℤ)+j).toNat = (S ∩ initialSegment a.n b.m).card)
    (hl : ((b.g : ℤ)-i).toNat+((b.g : ℤ)-j).toNat = (S \ initialSegment a.n b.m).card) :
    aggregateRemainder b S o i j = S \ aggregatePrefix b S o i := by
  classical
  let I := initialSegment a.n b.m
  let p := ((S ∩ I).orderEmbOfFin rfl).toEmbedding
  let q := ((S \ I).orderEmbOfFin rfl).toEmbedding
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let U := orderedPrefix o.1 k
  let V := orderedPrefix o.2 l
  have hS : (univ.map p) ∪ (univ.map q) = S := by
    dsimp only [p,q]
    rw [map_orderEmbOfFin_univ,map_orderEmbOfFin_univ]
    ext x
    simp [I]
  have hD : Disjoint ((univ : Row (S ∩ I).card).map p) ((univ : Row (S \ I).card).map q) := by
    dsimp only [p,q]
    rw [map_orderEmbOfFin_univ,map_orderEmbOfFin_univ]
    exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2)
  have hSplit (A : Row (S ∩ I).card) (B : Row (S \ I).card) :
      Aᶜ.map p ∪ Bᶜ.map q = S \ (A.map p ∪ B.map q) := by
    refine Eq.trans ?_ (congrArg (fun Z : Row a.n => Z \ (A.map p ∪ B.map q)) hS)
    rw [show Aᶜ = univ \ A from rfl,show Bᶜ = univ \ B from rfl,Finset.map_sdiff,Finset.map_sdiff]
    ext x
    simp only [mem_union,mem_sdiff]
    have hX (hx : x ∈ A.map p) : x ∈ univ.map p := by
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨y,mem_univ _,rfl⟩
    have hY (hy : x ∈ B.map q) : x ∈ univ.map q := by
      obtain ⟨y,_,rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨y,mem_univ _,rfl⟩
    have hd : ¬ (x ∈ univ.map p ∧ x ∈ univ.map q) := fun h => disjoint_left.mp hD h.1 h.2
    tauto
  have hPrefix : aggregatePrefix b S o i = U.map p ∪ V.map q := by
    unfold aggregatePrefix aggregateSegment
    rw [frozen_ordered_segment_prefix,frozen_ordered_segment_prefix]
  rw [hPrefix,aggregateRemainder,aggregateSegment,ordered_segment_suffix _ _ _ _ hk,
    ordered_segment_suffix _ _ _ _ hl]
  exact hSplit U V

/-- After averaging the private choice, the second-row bit in a
full frozen trial depends only on the current split of the aggregate. -/
theorem aggregate_full_remainder_mean_by_split {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (S : Row a.n)
    (o : AggregateOrders (initialSegment a.n b.m) S) (u : Fin f.count) (z i : ℤ)
    (hk : ((b.K : ℤ)+i).toNat+((b.K : ℤ)+(z-i)).toNat = (S ∩ initialSegment a.n b.m).card)
    (hl : ((b.g : ℤ)-i).toNat+((b.g : ℤ)-(z-i)).toNat = (S \ initialSegment a.n b.m).card) :
    (∑ v, f.weight v*(if aggregateFullRemainderBit f z S i (o,u) v = true then (1 : ℝ) else 0)) =
    if z-i ≤ -(M : ℤ) then 1 else if L < z-i then 0 else
      private_rank_mean f (z-i) (S \ aggregatePrefix b S o i) := by
  unfold aggregateFullRemainderBit
  by_cases h₁ : z-i ≤ -(M : ℤ)
  · simp [h₁,hf.2.1]
  · by_cases h₂ : L < z-i
    · simp [h₁,h₂]
    · simp only [if_neg h₁,if_neg h₂,aggregate_remainder_complement S o i (z-i) hk hl,private_rank_mean]

end WindowRanks

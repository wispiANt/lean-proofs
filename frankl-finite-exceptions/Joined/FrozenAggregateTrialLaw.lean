module

public import Joined.FrozenAggregateCoordinates
public import Joined.FrozenPairMarginal

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem ordered_segment_finCongr {m k n : ℕ} (h : m = k)
    (e : Fin k ↪ Fin n) (π : Equiv.Perm (Fin m)) (s v : ℕ) :
    orderedSegment e (Equiv.permCongr (finCongr h) π) s v =
      orderedSegment ((finCongr h).toEmbedding.trans e) π s v := by
  subst k
  rfl

/-- The increasing embeddings of the two parts of a frozen aggregate
give a canonical equivalence of its observed orders. -/
theorem frozen_aggregate_segment_coordinates {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (U : Row b.m) (V : Row b.N) :
    let I := initialSegment a.n b.m
    let A := rankPairRow b hm (U,V)
    ∃ E : (Equiv.Perm (Fin U.card) × Equiv.Perm (Fin V.card)) ≃ AggregateOrders I A,
      ∀ π s v t w,
        aggregateSegment I A (E π) s v t w =
          orderedSegment ((π.1.toEmbedding.trans (U.orderEmbOfFin rfl).toEmbedding).trans
            (rankPairInside b hm)) (Equiv.refl _) s v ∪
          orderedSegment ((π.2.toEmbedding.trans (V.orderEmbOfFin rfl).toEmbedding).trans
            (rankPairOutside b hm)) (Equiv.refl _) t w := by
  intro I A
  let k := U.card
  let l := V.card
  have hU : U.card = k := rfl
  have hV : V.card = l := rfl
  have hIn : (A ∩ I).card = k := by
    dsimp only [A,I]
    rw [rankPairRow_inside,card_map,hU]
  have hOut : (A \ I).card = l := by
    dsimp only [A,I]
    rw [rankPairRow_outside,card_map,hV]
  let E := (Equiv.permCongr (finCongr hIn.symm)).prodCongr
    (Equiv.permCongr (finCongr hOut.symm))
  have hE₁ :
      (finCongr hIn.symm).toEmbedding.trans ((A ∩ I).orderEmbOfFin rfl).toEmbedding =
        (U.orderEmbOfFin hU).toEmbedding.trans (rankPairInside b hm) := by
    have he : StrictMono (rankPairInside b hm) := by
      unfold rankPairInside
      exact OrderEmbedding.strictMono _
    have H := frozen_order_embedding_maps (rankPairInside b hm) he U hU
    rw [← H]
    apply Function.Embedding.ext
    intro i
    exact congrFun (orderEmbOfFin_unique ((card_map _).trans hU)
      (fun j => by
        rw [← rankPairRow_inside b hm (U,V)]
        exact (A ∩ I).orderEmbOfFin_mem rfl ((finCongr hIn.symm) j))
      (((A ∩ I).orderEmbOfFin rfl).strictMono.comp
        (fun i j hij => by change i.val < j.val; exact hij))) i
  have hE₂ :
      (finCongr hOut.symm).toEmbedding.trans ((A \ I).orderEmbOfFin rfl).toEmbedding =
        (V.orderEmbOfFin hV).toEmbedding.trans (rankPairOutside b hm) := by
    have he : StrictMono (rankPairOutside b hm) := by
      unfold rankPairOutside
      exact OrderEmbedding.strictMono _
    have H := frozen_order_embedding_maps (rankPairOutside b hm) he V hV
    rw [← H]
    apply Function.Embedding.ext
    intro i
    exact congrFun (orderEmbOfFin_unique ((card_map _).trans hV)
      (fun j => by
        rw [← rankPairRow_outside b hm (U,V)]
        exact (A \ I).orderEmbOfFin_mem rfl ((finCongr hOut.symm) j))
      (((A \ I).orderEmbOfFin rfl).strictMono.comp
        (fun i j hij => by change i.val < j.val; exact hij))) i
  refine ⟨E,?_⟩
  intro π
  have hSeg (s v t w : ℕ) :
      aggregateSegment I A (E π) s v t w =
        orderedSegment ((π.1.toEmbedding.trans (U.orderEmbOfFin hU).toEmbedding).trans (rankPairInside b hm))
          (Equiv.refl _) s v ∪
        orderedSegment ((π.2.toEmbedding.trans (V.orderEmbOfFin hV).toEmbedding).trans (rankPairOutside b hm))
          (Equiv.refl _) t w := by
    change orderedSegment _ (Equiv.permCongr (finCongr hIn.symm) π.1) s v ∪
      orderedSegment _ (Equiv.permCongr (finCongr hOut.symm) π.2) t w = _
    rw [ordered_segment_finCongr,ordered_segment_finCongr,hE₁,hE₂]
    simp only [orderedSegment,Equiv.refl_toEmbedding,Function.Embedding.refl_trans,
      Function.Embedding.trans_assoc]
    rfl
  exact hSeg

open Classical in
/-- For fixed private choices the frozen probability on an actual aggregate
decomposes into the two conditional orders of its two label subsets. -/
theorem frozen_aggregate_order_test {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {k l M : ℕ} {L : ℤ} (U : Row b.m) (V : Row b.N)
    (hU : U.card = k) (hV : V.card = l)
    (P Q : ℤ → Row a.n → Prop) (z : ℤ) :
    let I := initialSegment a.n b.m
    let A := rankPairRow b hm (U,V)
    (𝔼 o : AggregateOrders I A,
      let lo := max (-(M : ℤ)) (z-L)
      let hi := min L (z - (-(M : ℤ)))
      let i := clippedCutoff (lo-1) hi (fun i => P i (aggregatePrefix b A o i))
      if lo ≤ i ∧ (z-i ≤ -(M : ℤ) ∨ Q (z-i) (aggregateRemainder b A o i (z-i)))
        then (1 : ℝ) else 0) =
    (𝔼 π : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
      if frozenOrderPairPass
        ((π.1.toEmbedding.trans (U.orderEmbOfFin hU).toEmbedding).trans (rankPairInside b hm))
        ((π.2.toEmbedding.trans (V.orderEmbOfFin hV).toEmbedding).trans (rankPairOutside b hm))
        b.K b.g M L z P Q then (1 : ℝ) else 0) := by
  classical
  intro I A
  subst k
  subst l
  obtain ⟨E,hSeg⟩ := frozen_aggregate_segment_coordinates b hm U V
  symm
  refine expect_equiv E (fun _ => by simp) fun π _ => ?_
  have h := hSeg π
  dsimp only [A]
  simp only [aggregatePrefix,aggregateRemainder,frozenOrderPairPass,h,← add_sub_assoc]
  split_ifs <;> simp_all

end WindowRanks

module

public import Joined.FrozenAggregateCoordinates
public import Joined.MappedSubsetExpectation

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The intrinsic labels of a frozen aggregate embed in their
respective original parts, preserving the original row embeddings. -/
theorem aggregate_coordinate_embeddings {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (A : Row b.m) (B : Row b.N) :
    let I := initialSegment a.n b.m
    let S := rankPairRow b hm (A,B)
    ∃ p : Fin (S ∩ I).card ↪ Fin b.m, ∃ q : Fin (S \ I).card ↪ Fin b.N,
      univ.map p = A ∧ univ.map q = B ∧
      p.trans (rankPairInside b hm) = ((S ∩ I).orderEmbOfFin rfl).toEmbedding ∧
      q.trans (rankPairOutside b hm) = ((S \ I).orderEmbOfFin rfl).toEmbedding := by
  intro I S
  have hI : (S ∩ I).card = A.card := by
    dsimp only [S,I]
    rw [rankPairRow_inside,card_map]
  have hO : (S \ I).card = B.card := by
    dsimp only [S,I]
    rw [rankPairRow_outside,card_map]
  let p := (A.orderEmbOfFin hI.symm).toEmbedding
  let q := (B.orderEmbOfFin hO.symm).toEmbedding
  refine ⟨p,q,map_orderEmbOfFin_univ A hI.symm,map_orderEmbOfFin_univ B hO.symm,?_,?_⟩
  · apply Function.Embedding.ext
    intro x
    exact congrFun (orderEmbOfFin_unique rfl
      (fun y => by
        let z := rankPairInside b hm (p y)
        have hz : z ∈ A.map (rankPairInside b hm) :=
          mem_map.mpr ⟨p y,A.orderEmbOfFin_mem hI.symm y,rfl⟩
        exact (congrArg (fun T : Row a.n => z ∈ T) (rankPairRow_inside b hm (A,B))).mpr hz)
      ((show StrictMono (rankPairInside b hm) from OrderEmbedding.strictMono _).comp
        (A.orderEmbOfFin hI.symm).strictMono)) x
  · apply Function.Embedding.ext
    intro x
    exact congrFun (orderEmbOfFin_unique rfl
      (fun y => by
        let z := rankPairOutside b hm (q y)
        have hz : z ∈ B.map (rankPairOutside b hm) :=
          mem_map.mpr ⟨q y,B.orderEmbOfFin_mem hO.symm y,rfl⟩
        exact (congrArg (fun T : Row a.n => z ∈ T) (rankPairRow_outside b hm (A,B))).mpr hz)
      ((show StrictMono (rankPairOutside b hm) from OrderEmbedding.strictMono _).comp
        (B.orderEmbOfFin hO.symm).strictMono)) x

end WindowRanks

module

public import Joined.FrozenRankTestNest
public import Joined.GroupMergerIdentity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The private test of one row is the one-child instance of the
group merger experiment. -/
def privateGroupTests {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) : GroupRankTests b 1 M :=
  ⟨f.count,f.weight,f.test⟩

theorem private_group_tests_valid {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) : (privateGroupTests f).Valid := by
  refine ⟨hf.1,hf.2.1,by decide,?_⟩
  change ∀ (u : Fin f.count) j, ShiftedTest (d := 1*a.d)
    (fun X => if f.test u j X then 1 else 0)
  rw [Nat.one_mul]
  exact fun u j => (hf.2.2 u).2.2.2.2.2.2.2.2.1 j

private theorem ordered_segment_cast {m k n : ℕ} (h : m = k) (e : Fin m ↪ Fin n)
    (o : Equiv.Perm (Fin m)) (s t : ℕ) :
    orderedSegment e o s t =
      orderedSegment ((finCongr h.symm).toEmbedding.trans e)
        ((finCongr h).permCongr o) s t := by
  subst k
  rfl

noncomputable def fullPartOrdersEquiv {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) :
    FullPartOrders b ≃ ChainOrders b :=
  Equiv.prodCongr
    ((finCongr (show ((univ : Row a.n) ∩ initialSegment a.n b.m).card = b.m by
      rw [univ_inter,card_initialSegment hm])).permCongr)
    ((finCongr (show ((univ : Row a.n) \ initialSegment a.n b.m).card = b.N by
      rw [← compl_eq_univ_sdiff,card_compl,Fintype.card_fin,card_initialSegment hm]; rfl)).permCongr)

/-- The full aggregate order and the chain order use the same
delayed segments in ambient labels. -/
theorem full_part_orders_segment {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (o : FullPartOrders b) (s k t l : ℕ) :
    aggregateSegment (initialSegment a.n b.m) univ o s k t l =
      orderedSegment (rankPairInside b hm) (fullPartOrdersEquiv b hm o).1 s k ∪
        orderedSegment (rankPairOutside b hm) (fullPartOrdersEquiv b hm o).2 t l := by
  let I := initialSegment a.n b.m
  have hI : ((univ : Row a.n) ∩ I).card = b.m := by rw [univ_inter,card_initialSegment hm]
  have hO : ((univ : Row a.n) \ I).card = b.N := by
    rw [← compl_eq_univ_sdiff,card_compl,Fintype.card_fin,card_initialSegment hm]
    rfl
  have hA : (finCongr hI.symm).toEmbedding.trans
      (((univ : Row a.n) ∩ I).orderEmbOfFin rfl).toEmbedding = rankPairInside b hm := by
    apply Function.Embedding.ext
    intro i
    change (((univ : Row a.n) ∩ I).orderEmbOfFin hI) i = _
    simp only [rankPairInside,I,univ_inter]
    rfl
  have hB : (finCongr hO.symm).toEmbedding.trans
      (((univ : Row a.n) \ I).orderEmbOfFin rfl).toEmbedding = rankPairOutside b hm := by
    apply Function.Embedding.ext
    intro i
    change (((univ : Row a.n) \ I).orderEmbOfFin hO) i = _
    simp only [rankPairOutside,I,← compl_eq_univ_sdiff]
    rfl
  unfold aggregateSegment
  rw [ordered_segment_cast hI,ordered_segment_cast hO,hA,hB]
  rfl

end WindowRanks

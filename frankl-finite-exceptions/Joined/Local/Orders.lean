module

public import Joined.Long.StopRecovery
public import Joined.Mean.Gain

@[expose] public section

open Finset Filter Window WindowRanks WindowLong WindowMean Window.Pairs
open scoped BigOperators

namespace WindowLocal

/-- The numbering of `Fin n` used by `trialFront`, as a permutation. -/
noncomputable def frontOrder (n : ℕ) : Equiv.Perm (Fin n) :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

theorem front_map {n : ℕ} (e : Equiv.Perm (Fin n)) (k : ℤ) :
    (trialFront (Fin n) k).map e.toEmbedding = orderedPrefix (e * (frontOrder n)⁻¹) k.toNat := by
  ext x
  simp only [mem_map_equiv, trialFront, trialPrefix, orderedPrefix, mem_filter, mem_univ, true_and]
  rfl

theorem prefix_sdiff {n : ℕ} (e : Equiv.Perm (Fin n)) (t k : ℤ) :
    (trialBack (Fin n) t k).map e.toEmbedding =
      orderedPrefix (e * (frontOrder n)⁻¹) t.toNat \
        orderedPrefix (e * (frontOrder n)⁻¹) (t-k).toNat := by
  unfold trialBack
  rw [Finset.map_sdiff, front_map, front_map]

variable {a : Parameters} (b : Split a)

/-- An order of the trial read as an order of the chain. -/
noncomputable def chainOrder : TrialOrders (Fin b.m) (Fin b.N) ≃ ChainOrders b :=
  (Equiv.mulRight (frontOrder b.m)⁻¹).prodCongr (Equiv.mulRight (frontOrder b.N)⁻¹)

theorem chain_order_fst (p : TrialOrders (Fin b.m) (Fin b.N)) :
    (chainOrder b p).1 = p.1 * (frontOrder b.m)⁻¹ := rfl

theorem chain_order_snd (p : TrialOrders (Fin b.m) (Fin b.N)) :
    (chainOrder b p).2 = p.2 * (frontOrder b.N)⁻¹ := rfl

variable {b}

/-- The first row of a trial is the row of the chain. -/
theorem front_read (hm : b.m ≤ a.n) {A : Row b.m} {B : Row b.N} (hA : A.card = b.K)
    (hB : B.card = b.g) (s t : ℤ) (p : TrialOrders (Fin b.m) (Fin b.N)) (i : ℤ) :
    rankPairRow b hm (trialRead A B true s t p i) = (chainOfOrders (chainOrder b p)).row i := by
  rw [chain_row_as_rank_pair hm]
  simp only [trialRead, trialSegment, ite_true, front_map, hA, hB]
  rfl

theorem rank_pair_sdiff (hm : b.m ≤ a.n) (X Y : RowPair b.m b.N) :
    rankPairRow b hm (X.1 \ Y.1, X.2 \ Y.2) = rankPairRow b hm X \ rankPairRow b hm Y := by
  have hd (x : Fin b.m) (y : Fin b.N) : rankPairInside b hm x ≠ rankPairOutside b hm y := by
    have h1 : rankPairInside b hm x ∈ initialSegment a.n b.m := orderEmbOfFin_mem _ _ x
    have h2 : rankPairOutside b hm y ∈ (initialSegment a.n b.m)ᶜ := orderEmbOfFin_mem _ _ y
    intro h
    exact (mem_compl.mp h2) (h ▸ h1)
  have h1 : Disjoint (X.1.map (rankPairInside b hm)) (Y.2.map (rankPairOutside b hm)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := mem_map.mp hz
    obtain ⟨y, -, h⟩ := mem_map.mp hz'
    exact hd x y h.symm
  have h2 : Disjoint (X.2.map (rankPairOutside b hm)) (Y.1.map (rankPairInside b hm)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := mem_map.mp hz
    obtain ⟨y, -, h⟩ := mem_map.mp hz'
    exact hd y x h
  simp only [rankPairRow, Finset.map_sdiff]
  ext z
  have h3 : z ∈ _ → z ∉ _ := fun h => disjoint_left.mp h1 h
  have h4 : z ∈ _ → z ∉ _ := fun h => disjoint_left.mp h2 h
  simp only [mem_union, Finset.mem_sdiff]
  tauto

/-- The second row of a trial, read from the back, is the rest of the aggregate. -/
theorem back_read (hm : b.m ≤ a.n) {A : Row b.m} {B : Row b.N} (hA : A.card = b.K)
    (hB : B.card = b.g) {s t z : ℤ} (hs : s = 2 * (b.K : ℤ) + z) (ht : t = 2 * (b.g : ℤ) - z)
    (p : TrialOrders (Fin b.m) (Fin b.N)) (i : ℤ) :
    rankPairRow b hm (trialRead A B false s t p (z - i)) =
      aggregateRow b hm (chainOrder b p) z \ (chainOfOrders (chainOrder b p)).row i := by
  subst hs ht
  rw [chain_row_as_rank_pair hm, aggregateRow, ← rank_pair_sdiff]
  have h1 : 2 * (b.K : ℤ) + z - ((A.card : ℤ) + (z - i)) = (b.K : ℤ) + i := by rw [hA]; omega
  have h2 : 2 * (b.g : ℤ) - z - ((B.card : ℤ) - (z - i)) = (b.g : ℤ) - i := by rw [hB]; omega
  simp only [trialRead, trialSegment, Bool.false_eq_true, ite_false, prefix_sdiff, h1, h2]
  rfl

/-- The orders with the same aggregate form a coset of the stabilizer. -/
theorem same_aggregate (hm : b.m ≤ a.n) {s t z : ℤ} (hs : s = 2 * (b.K : ℤ) + z)
    (ht : t = 2 * (b.g : ℤ) - z) (c o : TrialOrders (Fin b.m) (Fin b.N)) :
    aggregateRow b hm (chainOrder b (c * o)) z = aggregateRow b hm (chainOrder b c) z ↔
      o ∈ trialOrdersAt (Fin b.m) (Fin b.N) s t := by
  have key {n : ℕ} (c o : Equiv.Perm (Fin n)) (F : Finset (Fin n)) :
      F.map (c * o).toEmbedding = F.map c.toEmbedding ↔ F.map o.toEmbedding = F := by
    rw [show (c * o).toEmbedding = o.toEmbedding.trans c.toEmbedding from rfl, ← Finset.map_map]
    exact (Finset.map_injective _).eq_iff
  unfold aggregateRow trialOrdersAt
  rw [mem_filter, ← hs, ← ht, ← key c.1 o.1, ← key c.2 o.2]
  simp only [mem_univ, true_and, front_map]
  constructor
  · intro h
    have h1 := (rankPairRow_subset_iff b hm _ _).mp h.le
    have h2 := (rankPairRow_subset_iff b hm _ _).mp h.ge
    exact ⟨h1.1.antisymm h2.1, h1.2.antisymm h2.2⟩
  · rintro ⟨h1, h2⟩
    exact congrArg (rankPairRow b hm) (Prod.ext h1 h2)

end WindowLocal

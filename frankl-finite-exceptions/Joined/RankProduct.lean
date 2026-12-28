module

public import Joined.ArcRows
public import Joined.Last.Avg
public import Joined.RankCoordinates

@[expose] public section

open Finset Window

namespace WindowRanks

theorem positionRow_eq_iff {n : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ range n) (hT : T ⊆ range n) :
    positionRow n S = positionRow n T ↔ S = T := by
  refine ⟨fun he => ?_, fun h => h ▸ rfl⟩
  ext x
  by_cases hx : x < n
  · let i : Fin n := ⟨x, hx⟩
    have h := congrArg (fun R => i ∈ R) he
    simpa [i] using Iff.of_eq h
  · exact ⟨fun hs => (hx (mem_range.mp (hS hs))).elim, fun ht => (hx (mem_range.mp (hT ht))).elim⟩

private theorem positionRow_prefix_inter {n y : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    prefixCount y (positionRow n S) = (S ∩ range y).card := by
  rw [positionRow_prefix (fun x hx => mem_range.mp (hS hx))]
  congr 1
  ext x
  simp

theorem rank_as_split_slice {a : Parameters} (b : Split a) (k : ℕ) :
    b.rank ((k : ℤ) - b.K) = Last.slice a.n b.m a.d k := by
  ext X
  rw [Split.rank, mem_filter, Window.mem_slice, Last.mem_slice]
  change X.card = a.d ∧ (prefixCount b.m X : ℤ) - b.K = k - b.K ↔
    X.card = a.d ∧ prefixCount b.m X = k
  omega

/-- A row of specified rank is exactly a pair of its two uniform slices.
Inside positions are reversed so their prefixes count suffixes of the
original inside population. -/
noncomputable def rankProductEquiv {a : Parameters} (b : Split a) (k l : ℕ)
    (hm : b.m ≤ a.n) (hkl : k + l = a.d) :
    ↥(b.rank ((k : ℤ) - b.K)) ≃ (↥(Window.slice b.m k) × ↥(Window.slice b.N l)) := by
  let projection (X : ↥(b.rank ((k : ℤ) - b.K))) :
      (↥(Window.slice b.m k) × ↥(Window.slice b.N l)) := by
    obtain ⟨hXsz, hXo⟩ := mem_filter.mp X.property
    have hXi : prefixCount b.m X.val = k := by
      unfold Split.offset at hXo
      omega
    have hXo' : (outsidePositions b X.val).card = l := by
      rw [outsidePositions_card, mem_slice.mp hXsz, hXi]
      omega
    refine (⟨positionRow b.m (insidePositions b X.val), mem_slice.mpr ?_⟩,
      ⟨positionRow b.N (outsidePositions b X.val), mem_slice.mpr ?_⟩)
    · rw [positionRow_card (fun x hx => mem_range.mp (insidePositions_subset b X.val hx)),
        insidePositions_card, hXi]
    · rw [positionRow_card (fun x hx => mem_range.mp (outsidePositions_subset b X.val hx)), hXo']
  refine Equiv.ofBijective projection ?_
  apply (Fintype.bijective_iff_injective_and_card projection).mpr
  constructor
  · intro X Y h
    apply Subtype.ext
    apply rankCoordinates_injective b
    apply Prod.ext
    · have he := congrArg (fun e => e.1.val) h
      exact (positionRow_eq_iff (insidePositions_subset b X.val)
        (insidePositions_subset b Y.val)).mp he
    · have he := congrArg (fun e => e.2.val) h
      exact (positionRow_eq_iff (outsidePositions_subset b X.val)
        (outsidePositions_subset b Y.val)).mp he
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      rank_as_split_slice, Last.card_slice hm (by omega),
      Window.slice, Window.slice, card_powersetCard, card_powersetCard, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin, show a.d - k = l by omega]
    rfl

theorem rankProductEquiv_inside_prefix {a : Parameters} (b : Split a) (k l : ℕ)
    (hm : b.m ≤ a.n) (hkl : k + l = a.d) (X : ↥(b.rank ((k : ℤ) - b.K)))
    (y : ℕ) (hy : y ≤ b.m) :
    prefixCount y ((rankProductEquiv b k l hm hkl X).1.val) =
      prefixCount b.m X.val - prefixCount (b.m - y) X.val := by
  change prefixCount y (positionRow b.m (insidePositions b X.val)) = _
  rw [positionRow_prefix_inter (insidePositions_subset b X.val), insidePositions_prefixCount b X.val hy]

theorem rankProductEquiv_outside_prefix {a : Parameters} (b : Split a) (k l : ℕ)
    (hm : b.m ≤ a.n) (hkl : k + l = a.d) (X : ↥(b.rank ((k : ℤ) - b.K))) (y : ℕ) :
    prefixCount y ((rankProductEquiv b k l hm hkl X).2.val) =
      prefixCount (b.m + y) X.val - prefixCount b.m X.val := by
  change prefixCount y (positionRow b.N (outsidePositions b X.val)) = _
  rw [positionRow_prefix_inter (outsidePositions_subset b X.val), outsidePositions_prefixCount]

end WindowRanks

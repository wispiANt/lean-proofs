module

public import FranklWangUniform.Tail

@[expose] public section

namespace FranklWangUniform

open Finset

noncomputable section

variable {p : EndpointParameters} (T : TailData p)

/-- The eligible residuals at a fixed first-failure pair (R,v).
The active tail corresponding to `S` is the complement of `R ∪ S` in the tail. -/
def firstFailureResiduals (R : Finset (Fin p.n)) : Family p.n :=
  ((T.tail \ R).powersetCard (p.q - R.card)).filter
    fun S => T.tail \ (R ∪ S) ∈ T.single

/-- The structural input to the Erdős–Ko–Rado bound in the higher-rank
part of the missing-set count. -/
theorem firstFailure_intersect {R : Finset (Fin p.n)} {v : Fin p.n}
    (hR : R ⊆ T.tail) (hv : v ∈ R) (hlegal : R.erase v ∈ T.legal) :
    PairwiseIntersecting 1 (firstFailureResiduals T R) := by
  intro S hS S' hS'
  obtain ⟨hSr, hx⟩ := mem_filter.mp hS
  obtain ⟨hS'r, hx'⟩ := mem_filter.mp hS'
  have hSsub := (mem_powersetCard.mp hSr).1
  have hS'sub := (mem_powersetCard.mp hS'r).1
  by_contra! h
  have hd : Disjoint S S' := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega
  have hSx' : S ⊆ T.tail \ (R ∪ S') := by
    intro i hi
    obtain ⟨hit, hin⟩ := mem_sdiff.mp (hSsub hi)
    exact mem_sdiff.mpr ⟨hit, fun hu => (mem_union.mp hu).elim hin (disjoint_left.mp hd hi)⟩
  have hvx' : v ∈ T.tail \ (T.tail \ (R ∪ S')) :=
    mem_sdiff.mpr ⟨hR hv, fun h => (mem_sdiff.mp h).2 (mem_union_left _ hv)⟩
  have hl := T.legal_down (T.single_extension_legal hx' hvx') (insert_subset_insert _ hSx')
  apply T.active_no_cover hx hl hlegal
  intro i hi
  obtain ⟨hit, hin⟩ := mem_sdiff.mp hi
  have hRS : i ∈ R ∪ S := by
    by_contra hk
    exact hin (mem_sdiff.mpr ⟨hit, hk⟩)
  rcases mem_union.mp hRS with hiR | hiS
  · by_cases he : i = v
    · exact mem_union_left _ (mem_insert.mpr (Or.inl he))
    · exact mem_union_right _ (mem_erase.mpr ⟨he, hiR⟩)
  · exact mem_union_left _ (mem_insert_of_mem hiS)

end

end FranklWangUniform

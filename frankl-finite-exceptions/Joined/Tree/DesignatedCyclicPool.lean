module

public import Joined.Tree.ActualDesignatedTiltedFailure
public import Joined.Tree.DesignatedCyclicIntervals

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Applying an ambient relabeling after the cyclic allocation is
the same as allocating the relabeled slot list. -/
theorem cyclic_interval_labels_map {m n slots rows : ℕ}
    (label : Fin slots ↪ Fin m) (σ : Fin m ↪ Fin n) (start count : ℕ) :
    cyclicIntervalLabels (rows := rows) (label.trans σ) start count =
      (cyclicIntervalLabels (rows := rows) label start count).map σ := by
  ext x
  simp only [cyclicIntervalLabels,cyclicRecipientLabels,mem_biUnion,mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact ⟨label j,⟨i,hi,j,hj,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,hi,j,hj,rfl⟩,rfl⟩
    exact ⟨i,hi,j,hj,rfl⟩

/-- Each branch node admits two fixed positional parts of the repair
pool. No inside marked hole lies in the pool. The outside marked
occupancy consists exactly of the marked slots received by this
node, even when ordinary repeats complete the same cycle. -/
theorem designated_fixed_pool_occupancy {m N K g L b : ℕ}
    (A M : Row m) (B T R : Row N) (hM : M ⊆ A) (hT : T ⊆ B) (hR : R ⊆ B)
    (hRsize : R.card ≤ b*g) (hI : b*(K-L) ≤ m-A.card)
    (hO : b*(g+L)-R.card ≤ N-B.card) :
    ∃ P : Row m, ∃ Q : Row N,
      P ∈ Aᶜ.powersetCard (b*(K-L)) ∧ Q ∈ Bᶜ.powersetCard (b*(g+L)-R.card) ∧
      P ∈ slice m (b*(K-L)) ∧ Q∪R ∈ slice N (b*(g+L)) ∧
      M∩P = ∅ ∧ T∩(Q∪R) = T∩R := by
  obtain ⟨P,hP⟩ := powersetCard_nonempty.mpr
    (show b*(K-L) ≤ Aᶜ.card by simpa only [card_compl,Fintype.card_fin] using hI)
  obtain ⟨Q,hQ⟩ := powersetCard_nonempty.mpr
    (show b*(g+L)-R.card ≤ Bᶜ.card by simpa only [card_compl,Fintype.card_fin] using hO)
  obtain ⟨hPa,hPc⟩ := mem_powersetCard.mp hP
  obtain ⟨hQb,hQc⟩ := mem_powersetCard.mp hQ
  have hd : Disjoint Q R := disjoint_compl_left.mono hQb hR
  have ht : Disjoint T Q := disjoint_compl_right.mono hT hQb
  have hm : Disjoint M P := disjoint_compl_right.mono hM hPa
  refine ⟨P,Q,hP,hQ,mem_powersetCard.mpr ⟨subset_univ _,hPc⟩,?_,disjoint_iff_inter_eq_empty.mp hm,?_⟩
  · refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_union_of_disjoint hd,hQc,Nat.sub_add_cancel]
    exact hRsize.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp ht,empty_union]

end WindowTree

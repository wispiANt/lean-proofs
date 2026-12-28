module

public import Joined.Location.EmbeddingTransfer

@[expose] public section

namespace Window.Location

open Finset

/-- Insert a fixed number of zeros into a prescribed set of positions. -/
noncomputable def restrictedInsertion {L l : ℕ} (A : Row L) (f : Test L) : Test l :=
  fun X =>
    let I := (slice L l).filter (fun I => Iᶜ ⊆ A)
    (∑ Y ∈ I.attach, f (X.map (Y.val.orderEmbOfFin (mem_slice.mp (mem_filter.mp Y.property).1)).toEmbedding)) /
      (I.card:ℝ)

def complPerm (L : ℕ) : Equiv.Perm (Row L) where
  toFun := compl
  invFun := compl
  left_inv := compl_compl
  right_inv := compl_compl

private theorem complPerm_symm_apply (L : ℕ) (X : Row L) : (complPerm L).symm X = Xᶜ := rfl

private theorem complement_restricted_slice {L l : ℕ} (A : Row L) (hl : l ≤ L) :
    ((slice L l).filter (fun I => Iᶜ ⊆ A)).map
        (complPerm L).toEmbedding = A.powersetCard (L-l) := by
  ext Y
  have hY : Y.card ≤ L := by simpa using card_le_univ Y
  simp only [mem_map_equiv,complPerm_symm_apply,mem_filter,compl_compl,
    mem_slice,mem_powersetCard,card_compl,Fintype.card_fin]
  constructor <;> rintro ⟨h₁,h₂⟩
  · exact ⟨h₂,by omega⟩
  · exact ⟨by omega,h₁⟩

theorem complement_restricted_containing {L l : ℕ} (A X : Row L) (hl : l ≤ L) :
    (((slice L l).filter (fun I => Iᶜ ⊆ A)).filter (X ⊆ ·)).map
        (complPerm L).toEmbedding = (A \ X).powersetCard (L-l) := by
  ext Y
  have hY : Y.card ≤ L := by simpa using card_le_univ Y
  simp only [mem_map_equiv,complPerm_symm_apply,mem_filter,
    compl_compl,mem_slice,mem_powersetCard,card_compl,Fintype.card_fin]
  have hEq : Y ⊆ A \ X ↔ Y ⊆ A ∧ X ⊆ Yᶜ := by
    constructor
    · intro h
      exact ⟨fun z hz => (mem_sdiff.mp (h hz)).1,
        fun z hz => mem_compl.mpr (fun hy => (mem_sdiff.mp (h hy)).2 hz)⟩
    · rintro ⟨h₁,h₂⟩ z hz
      exact mem_sdiff.mpr ⟨h₁ hz, fun hx => (mem_compl.mp (h₂ hx)) hz⟩
  rw [hEq]
  constructor <;> rintro ⟨h₁,h₂⟩
  · exact ⟨⟨h₁.2,h₂⟩,by omega⟩
  · exact ⟨⟨by omega,h₁.1⟩,h₁.2⟩

theorem restricted_insert_positions_card {L l : ℕ} (A : Row L) (hl : l ≤ L) :
    ((slice L l).filter (fun I => Iᶜ ⊆ A)).card = A.card.choose (L-l) := by
  rw [← card_map (complPerm L).toEmbedding,complement_restricted_slice A hl,card_powersetCard]

/-- The mean of a restricted zero insertion is the target sum weighted
by the number of possible zero positions in the prescribed interval. -/
theorem restricted_insertion_mean {L l d : ℕ} (A : Row L) (hl : l ≤ L) (f : Test L) :
    expectation (slice l d) (restrictedInsertion A f) =
      (∑ X ∈ slice L d, ((A \ X).card.choose (L-l):ℝ)*f X) /
        ((A.card.choose (L-l):ℝ)*(l.choose d:ℝ)) := by
  let C := (slice L l).filter (fun I => Iᶜ ⊆ A)
  have hC : C.card = A.card.choose (L-l) := by
    rw [← card_map (complPerm L).toEmbedding,complement_restricted_slice A hl,
      card_powersetCard]
  have hL (I : Row L) (hI : I ∈ C) : I.card = l := mem_slice.mp (mem_filter.mp hI).1
  have hSum (I : ↥C) :
      (∑ X ∈ slice l d, f (X.map (I.val.orderEmbOfFin (hL I.val I.property)).toEmbedding)) =
        ∑ Y ∈ I.val.powersetCard d, f Y := by
    have he : I.val.powersetCard d = (slice l d).map
        (Finset.mapEmbedding (I.val.orderEmbOfFin (hL I.val I.property)).toEmbedding).toEmbedding := by
      conv_lhs => rw [← map_orderEmbOfFin_univ I.val (hL I.val I.property)]
      rw [Finset.powersetCard_map]
      rfl
    rw [he,sum_map]
    rfl
  have hAlt (I : Row L) (hI : I ∈ C) :
      I.powersetCard d = (slice L d).filter (fun X => X ⊆ I) := by
    ext X
    simp only [slice,mem_powersetCard,mem_filter]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨⟨subset_univ _,h₂⟩,h₁⟩,fun ⟨⟨_,h₁⟩,h₂⟩ => ⟨h₂,h₁⟩⟩
  unfold expectation restrictedInsertion
  change (∑ X ∈ slice l d, (∑ I ∈ C.attach, f (X.map
    (I.val.orderEmbOfFin (hL I.val I.property)).toEmbedding))/(C.card:ℝ))/_ = _
  have hS : (slice l d).card = l.choose d := by rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
  rw [← sum_div,div_div,hC,hS,sum_comm,sum_congr rfl (fun I (_ : I ∈ C.attach) => hSum I),
    sum_attach C (fun I : Row L => ∑ Y ∈ I.powersetCard d, f Y)]
  congr 1
  calc
    _ = ∑ I ∈ C, ∑ X ∈ (slice L d).filter (fun X => X ⊆ I), f X :=
      sum_congr rfl fun I hI => by rw [hAlt I hI]
    _ = ∑ X ∈ slice L d, ∑ I ∈ C.filter (fun I => X ⊆ I), f X := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro X _
      rw [sum_const,nsmul_eq_mul,← card_map (complPerm L).toEmbedding,
        complement_restricted_containing A X hl,card_powersetCard]

end Window.Location

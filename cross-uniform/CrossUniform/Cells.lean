module

public import CrossUniform.Basic
public import Mathlib.Data.Finset.Prod

@[expose] public section

open Finset
namespace CrossUniform
variable {n k a b : ℕ} {S T Z X : Finset (Fin n)}

/-- A fixed trace Z on the middle part T ∖ S, with prescribed counts
inside S and outside T. -/
def cell (S T Z : Finset (Fin n)) (a b : ℕ) :=
  ((S.powersetCard a) ×ˢ ((univ \ T).powersetCard b)).image
    (fun p => p.1 ∪ Z ∪ p.2)

theorem cell_iff (hst : S ⊆ T) (hz : Z ⊆ T \ S) :
    X ∈ cell S T Z a b ↔ (X ∩ S).card = a ∧ X ∩ (T \ S) = Z ∧ (X \ T).card = b := by
  have decomp (U V : Finset (Fin n)) (hu : U ⊆ S) (hv : V ⊆ univ \ T) :
      (U ∪ Z ∪ V) ∩ S = U ∧ (U ∪ Z ∪ V) ∩ (T \ S) = Z ∧ (U ∪ Z ∪ V) \ T = V := by
    simp only [Finset.subset_iff,mem_sdiff,mem_univ,true_and] at hst hz hu hv
    refine ⟨?_,?_,?_⟩ <;> ext x <;> simp <;> grind
  rw [cell,mem_image]
  constructor
  · rintro ⟨⟨U,V⟩,hp,rfl⟩
    simp only [mem_product,mem_powersetCard] at hp
    obtain ⟨h1,h2,h3⟩ := decomp U V hp.1.1 hp.2.1
    exact ⟨(congrArg card h1).trans hp.1.2,h2,(congrArg card h3).trans hp.2.2⟩
  · rintro ⟨h1,rfl,h3⟩
    refine ⟨(X ∩ S,X \ T),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,h1⟩,
      mem_powersetCard.mpr ⟨?_,h3⟩⟩,?_⟩
    · exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    · ext x; simp; grind

theorem cell_card (hst : S ⊆ T) (hz : Z ⊆ T \ S) (a b : ℕ) :
    (cell S T Z a b).card = S.card.choose a * (n-T.card).choose b := by
  unfold cell
  rw [card_image_of_injOn,card_product,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin]
  rintro ⟨U,V⟩ h ⟨U',V'⟩ h' eq
  simp only [mem_coe,mem_product,mem_powersetCard,Finset.subset_iff,mem_sdiff,
    mem_univ,true_and] at h h'
  simp only [Finset.subset_iff,mem_sdiff] at hst hz
  simp only [Finset.ext_iff,mem_union] at eq
  apply Prod.ext <;> ext x <;> dsimp <;> grind

theorem partition_card (hst : S ⊆ T) (X : Finset (Fin n)) :
    X.card = (X ∩ S).card + (X ∩ (T \ S)).card + (X \ T).card := by
  have e : X ∩ (T \ S) = (X ∩ T) \ S := by ext; simp [and_assoc]
  rw [e,card_sdiff,card_sdiff,inter_comm T X, show S ∩ (X ∩ T) = X ∩ S by
    ext x; simp; grind]
  have := card_le_card (inter_subset_inter (Subset.rfl : X ⊆ X) hst)
  have := card_le_card (show X ∩ T ⊆ X from inter_subset_left)
  omega

def threshold (S : Finset (Fin n)) (k a : ℕ) :=
  (layer n k).filter fun F => a ≤ (F ∩ S).card

theorem threshold_step (S : Finset (Fin n)) (h : a ≤ k) :
    (threshold S k a).card = (threshold S k (a+1)).card +
      S.card.choose a * (n-S.card).choose (k-a) := by
  have hsub : threshold S k (a+1) ⊆ threshold S k a := by
    intro X hx
    simp only [threshold,mem_filter] at *
    exact ⟨hx.1,by omega⟩
  have he : threshold S k a \ threshold S k (a+1) = cell S S ∅ a (k-a) := by
    ext X
    rw [cell_iff Subset.rfl (empty_subset _)]
    have hh := partition_card (Subset.rfl : S ⊆ S) X
    simp only [show S \ S = ∅ by simp,inter_empty,card_empty,threshold,mem_sdiff,mem_filter,mem_layer,true_and] at *
    omega
  have hh := card_sdiff_add_card_eq_card hsub
  rw [he,cell_card Subset.rfl (empty_subset _),Nat.add_comm] at hh
  exact hh.symm

theorem threshold_card (k a : ℕ) (he : S.card = T.card) :
    (threshold S k a).card = (threshold T k a).card := by
  induction a with
  | zero => simp [threshold]
  | succ a ih =>
    by_cases h : a ≤ k
    · rw [threshold_step S h,threshold_step T h,he] at ih
      omega
    · have empty (U : Finset (Fin n)) : threshold U k (a+1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro X hx
        have hh := card_le_card (show X ∩ U ⊆ X from inter_subset_left)
        simp only [threshold,mem_filter,mem_layer] at hx
        omega
      rw [empty S,empty T]

theorem model_card_eq (k t j : ℕ) (he : S.card = T.card) :
    (model k t j S).card = (model k t j T).card := threshold_card k (t+j) he

end CrossUniform

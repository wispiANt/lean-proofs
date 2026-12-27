module

public import PachTardos.Balance
public import PachTardos.Definitions

@[expose] public section

noncomputable section
namespace PT.Relabel
open Finset Rank
variable {α : Type*} [DecidableEq α] {I E : Finset α}
  {A B : Finset (Finset α)} {t : ℕ}

def idx (I : Finset α) : Fin I.card ↪ α :=
  I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

def decode (I : Finset α) (X : Finset (Fin I.card)) := Xᶜ.map (idx I)
def view (I : Finset α) (A : Finset (Finset α)) : Family I.card :=
  univ.filter fun X => decode I X ∈ A

omit [DecidableEq α] in
lemma map_univ (I : Finset α) : univ.map (idx I) = I := by
  refine eq_of_subset_of_card_le ?_ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact (I.equivFin.symm y).2

omit [DecidableEq α] in
lemma decode_sub (X : Finset (Fin I.card)) : decode I X ⊆ I := by
  have hh : Xᶜ.map (idx I) ⊆ univ.map (idx I) := map_subset_map.mpr (subset_univ _)
  rwa [map_univ] at hh

lemma surj (he : E ⊆ I) : ∃ X, decode I X = E := by
  let X := univ.filter fun i => idx I i ∈ E
  refine ⟨Xᶜ,?_⟩
  rw [decode,compl_compl]
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hi).2
  · intro hx
    have hh : x ∈ univ.map (idx I) := by rw [map_univ];exact he hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hh
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩

omit [DecidableEq α] in
lemma inj (I : Finset α) : Function.Injective (decode I) := by
  intro X Y h
  have hh : Xᶜ = Yᶜ := map_injective (idx I) h
  simpa using congrArg (fun X : Finset (Fin I.card) => Xᶜ) hh

lemma inverse (ha : A ⊆ I.powerset) : (view I A).image (decode I) = A := by
  ext E
  constructor
  · intro h
    obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  · intro he
    obtain ⟨X,rfl⟩ := surj (mem_powerset.mp (ha he))
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

lemma view_card (ha : A ⊆ I.powerset) : (view I A).card = A.card :=
  (card_image_of_injective (view I A) (inj I)).symm.trans (congrArg card (inverse ha))

lemma union_size (X Y : Finset (Fin I.card)) :
    (decode I X ∪ decode I Y).card + (X ∩ Y).card = I.card := by
  rw [decode,decode,← map_union,card_map,show Xᶜ ∪ Yᶜ = (X ∩ Y)ᶜ from compl_inf.symm]
  simpa using Finset.card_compl_add_card (X ∩ Y)

lemma view_cross (ht : t ≤ I.card) (h : admissible (I.card-t) A B) :
    cross t (view I A) (view I B) := by
  intro X hx Y hy
  have h1 := h _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
  have h2 := union_size X Y
  omega

lemma original_cross {X Y : Family I.card} (h : cross t X Y) :
    admissible (I.card-t) (X.image (decode I)) (Y.image (decode I)) := by
  intro E he F hf
  obtain ⟨S,hs,rfl⟩ := mem_image.mp he
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hf
  have h1 := h S hs T ht
  have h2 := union_size S T
  omega
end PT.Relabel

namespace PT.Relabel
open Finset Rank Height
variable {α : Type*} [LinearOrder α] {I : Finset α}
  {A : Finset (Finset α)} {a : ℕ}

lemma omitted (X S : Finset (Fin I.card)) :
    (decode I X ∩ S.map (idx I)).card + (X ∩ S).card = S.card := by
  have he : Xᶜ ∩ S = S \ X := by ext; simp [and_comm]
  rw [decode,← map_inter,card_map,he,inter_comm X S]
  exact card_sdiff_add_card_inter _ _

lemma active_block (ha : A ⊆ I.powerset) (hs : ∀ i ∈ I, active i A)
    (S : Finset α) (hsub : S ⊆ I)
    (he : ∀ E ⊆ I, E ∈ A ↔ (E ∩ S).card ≤ a) : A = cap I a ∧ S = I := by
  have hh : I ⊆ S := by
    intro i hi
    by_contra hn
    obtain ⟨E,hE⟩ := hs i hi
    obtain ⟨hp,hm⟩ := mem_sdiff.mp hE
    obtain ⟨he',hn'⟩ := mem_filter.mp hp
    have hei := mem_powerset.mp (ha he')
    apply hm
    refine minus_iff.mpr ⟨hn',(he _ (insert_subset hi hei)).mpr ?_⟩
    have h : insert i E ∩ S = E ∩ S := by
      ext x
      by_cases hx : x = i <;> simp [hx,hn]
    rw [h]
    exact (he E hei).mp he'
  have hsi := Subset.antisymm hsub hh
  refine ⟨?_,hsi⟩
  subst S
  ext E
  by_cases he' : E ⊆ I
  · rw [he E he',inter_eq_left.mpr he',cap_iff]
    simp [he']
  · exact iff_of_false (fun h => he' (mem_powerset.mp (ha h))) (fun h => he' (cap_iff.mp h).1)

lemma full_view (ha : A ⊆ I.powerset)
    (he : ∀ X, X ∈ view I A ↔ I.card - a ≤ X.card) (hle : a ≤ I.card) :
    A = cap I a := by
  ext E
  by_cases h : E ⊆ I
  · obtain ⟨X,rfl⟩ := surj h
    have hh := union_size X X
    simp only [union_idempotent,inter_self] at hh
    have h1 := he X
    simp only [view,mem_filter,mem_univ,true_and] at h1
    rw [h1,cap_iff]
    exact ⟨fun h' => ⟨h,by omega⟩,fun h' => by omega⟩
  · exact iff_of_false (fun he => h (mem_powerset.mp (ha he))) (fun he => h (cap_iff.mp he).1)

lemma block_view (ha : A ⊆ I.powerset) (hs : ∀ i ∈ I, active i A)
    {S : Finset (Fin I.card)} {u : ℕ} (hc : S.card = u+a)
    (he : ∀ X, X ∈ view I A ↔ u ≤ (X ∩ S).card) :
    A = cap I a ∧ I.card = u+a := by
  have hsub : S.map (idx I) ⊆ I := (map_subset_map.mpr (subset_univ S)).trans (map_univ I).subset
  have hmem (E) (hE : E ⊆ I) : E ∈ A ↔ (E ∩ S.map (idx I)).card ≤ a := by
    obtain ⟨X,rfl⟩ := surj hE
    have hh := omitted X S
    have h1 := he X
    simp only [view,mem_filter,mem_univ,true_and] at h1
    rw [h1]
    omega
  obtain ⟨hcap,hfull⟩ := active_block ha hs _ hsub hmem
  exact ⟨hcap,(congrArg card hfull).symm.trans ((card_map _).trans hc)⟩
end PT.Relabel

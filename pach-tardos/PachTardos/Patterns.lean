module

public import PachTardos.Envelope

@[expose] public section

noncomputable section
namespace PT.Height
open Finset
variable {α : Type*} [DecidableEq α] {C T E F : Finset α}
  {A B : Finset (Finset α)} {K : ℤ}

/-- The first row records tail inclusions and the second tail omissions. -/
def left (C T E : Finset α) := (T \ E, (C ∩ E).card)
def right (C T E : Finset α) := (T ∩ E, (C ∩ E).card)
def decodeL (C T : Finset α) (U : Patterns α) :=
  (C ∪ T).powerset.filter fun E => left C T E ∈ U
def decodeR (C T : Finset α) (U : Patterns α) :=
  (C ∪ T).powerset.filter fun E => right C T E ∈ U

def budget (K : ℤ) (T : Finset α) (A B : Finset (Finset α)) :=
  ∀ E ∈ A, ∀ F ∈ B, ((E ∪ F).card : ℤ) ≤ K + T.card

def maximal (C T : Finset α) (K : ℤ) (A B : Finset (Finset α)) :=
  ∀ A' B', A' ⊆ (C ∪ T).powerset → B' ⊆ (C ∪ T).powerset →
    budget K T A' B' → A ⊆ A' → B ⊆ B' → A = A' ∧ B = B'

def symmetric (C T : Finset α) (A : Finset (Finset α)) :=
  ∀ E ∈ A, ∀ F ⊆ C ∪ T, left C T F = left C T E → F ∈ A

lemma encodeL_valid : valid T C.card (A.image (left C T)) := by
  intro a ha
  obtain ⟨E,_,rfl⟩ := mem_image.mp ha
  exact ⟨sdiff_subset,Int.ofNat_le.mpr (card_le_card inter_subset_left)⟩

lemma encodeR_valid : valid T C.card (B.image (right C T)) := by
  intro a ha
  obtain ⟨E,_,rfl⟩ := mem_image.mp ha
  exact ⟨inter_subset_left,Int.ofNat_le.mpr (card_le_card inter_subset_left)⟩

lemma encode_parts (h : Disjoint C T) (he : E ⊆ C) (hf : F ⊆ T) :
    left C T (E ∪ F) = (T \ F,E.card) ∧ right C T (E ∪ F) = (F,E.card) := by
  have h1 : C ∩ (E ∪ F) = E := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun hh => hh.2.resolve_right (fun hi => disjoint_left.mp h hh.1 (hf hi)),
      fun hi => ⟨he hi,Or.inl hi⟩⟩
  have h2 : T ∩ (E ∪ F) = F := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun hh => hh.2.resolve_left (fun hi => disjoint_left.mp h (he hi) hh.1),
      fun hi => ⟨hf hi,Or.inr hi⟩⟩
  have h3 : T \ (E ∪ F) = T \ F := by
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun hh => ⟨hh.1,fun hi => hh.2 (.inr hi)⟩,
      fun hh => ⟨hh.1,fun hi => disjoint_left.mp h (he (hi.resolve_right hh.2)) hh.1⟩⟩
  simp [left,right,h1,h2,h3]

lemma union_count (h : Disjoint C T) (he : E ⊆ C ∪ T) (hf : F ⊆ C ∪ T) :
    (E ∪ F).card + ((left C T E).1 \ (right C T F).1).card =
      ((C ∩ E) ∪ (C ∩ F)).card + T.card := by
  have h1 : (C ∩ E) ∪ (C ∩ F) = C ∩ (E ∪ F) := (inter_union_distrib_left _ _ _).symm
  have h2 : (left C T E).1 \ (right C T F).1 = T \ (T ∩ (E ∪ F)) := by
    ext i
    simp only [left,right,mem_sdiff,mem_inter,mem_union]
    tauto
  have h3 : C ∩ (E ∪ F) ∪ T ∩ (E ∪ F) = E ∪ F := by
    rw [← union_inter_distrib_right,inter_eq_right.mpr (union_subset he hf)]
  have hd : Disjoint (C ∩ (E ∪ F)) (T ∩ (E ∪ F)) := h.mono inter_subset_left inter_subset_left
  have h4 := card_union_of_disjoint hd
  rw [h3] at h4
  rw [h1,h2,h4,card_sdiff_of_subset inter_subset_left]
  have := card_le_card (show T ∩ (E ∪ F) ⊆ T from inter_subset_left)
  omega

lemma decode_test {U V : Patterns α} (h : Disjoint C T) (ht : test K U V) :
    budget K T (decodeL C T U) (decodeR C T V) := by
  intro E he F hf
  obtain ⟨hes,heu⟩ := mem_filter.mp he
  obtain ⟨hfs,hfv⟩ := mem_filter.mp hf
  have hh := ht _ heu _ hfv
  have hc := union_count h (mem_powerset.mp hes) (mem_powerset.mp hfs)
  have hl := card_union_le (C ∩ E) (C ∩ F)
  simp only [left,right] at hh hc
  omega

lemma saturated_of_maximal (h : Disjoint C T)
    (ha : A ⊆ (C ∪ T).powerset) (hb : B ⊆ (C ∪ T).powerset)
    (hm : maximal C T K A B) :
    saturated T K C.card (A.image (left C T)) (B.image (right C T)) := by
  intro U V hu hv ht hai hbi
  obtain ⟨h1,h2⟩ := hm _ _ (filter_subset _ _) (filter_subset _ _) (decode_test h ht)
    (fun E he => mem_filter.mpr ⟨ha he,hai (mem_image_of_mem _ he)⟩)
    (fun E he => mem_filter.mpr ⟨hb he,hbi (mem_image_of_mem _ he)⟩)
  constructor
  · refine Subset.antisymm hai ?_
    intro a ha'
    obtain ⟨hs,hc⟩ := hu a ha'
    obtain ⟨D,hd,he⟩ := exists_subset_card_eq (show a.2 ≤ C.card by omega)
    have e := (encode_parts h hd (show T \ a.1 ⊆ T from sdiff_subset)).1
    rw [Finset.sdiff_sdiff_eq_self hs,he,Prod.mk.eta] at e
    rw [h1]
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union hd sdiff_subset),
      e.symm ▸ ha'⟩,e⟩
  · refine Subset.antisymm hbi ?_
    intro b hb'
    obtain ⟨hs,hc⟩ := hv b hb'
    obtain ⟨D,hd,he⟩ := exists_subset_card_eq (show b.2 ≤ C.card by omega)
    have e := (encode_parts h hd hs).2
    rw [he,Prod.mk.eta] at e
    rw [h2]
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union hd hs),
      e.symm ▸ hb'⟩,e⟩

lemma pack (hf : F ⊆ C) {n : ℕ} (hn : n ≤ C.card) :
    ∃ D ⊆ C, D.card = n ∧ (D ∪ F).card = min C.card (n+F.card) := by
  have hle := card_le_card hf
  have hc := card_sdiff_of_subset hf
  rcases le_total n (C \ F).card with h | h
  · obtain ⟨D,hd,he⟩ := exists_subset_card_eq h
    have hh : Disjoint D F := disjoint_left.mpr fun _ hh => (mem_sdiff.mp (hd hh)).2
    exact ⟨D,hd.trans sdiff_subset,he,by rw [card_union_of_disjoint hh]; omega⟩
  · obtain ⟨D,hs,hd,he⟩ := exists_subsuperset_card_eq sdiff_subset h hn
    have heq : D ∪ F = C := by
      refine Subset.antisymm (union_subset hd hf) ?_
      intro x hx
      by_cases h : x ∈ F
      · exact mem_union_right _ h
      · exact mem_union_left _ (hs (mem_sdiff.mpr ⟨hx,h⟩))
    exact ⟨D,hd,he,by rw [heq]; omega⟩

lemma truncated_test (h : Disjoint C T) (ha : A ⊆ (C ∪ T).powerset)
    (hb : B ⊆ (C ∪ T).powerset) (hs : symmetric C T A) (ht : budget K T A B) :
    ∀ a ∈ A.image (left C T), ∀ b ∈ B.image (right C T),
      (min C.card (a.2+b.2) : ℕ) ≤ K + ((a.1 \ b.1).card : ℤ) := by
  intro a h1 b h2
  obtain ⟨E,he,rfl⟩ := mem_image.mp h1
  obtain ⟨F,hf,rfl⟩ := mem_image.mp h2
  obtain ⟨D,hd,heq,hmin⟩ := pack (show C ∩ F ⊆ C from inter_subset_left)
    (n := (C ∩ E).card) (card_le_card inter_subset_left)
  have hnew : left C T (D ∪ (T ∩ E)) = left C T E := by
    rw [(encode_parts h hd inter_subset_left).1,heq]
    have hh : T \ (T ∩ E) = T \ E := by ext; simp
    rw [hh]
    rfl
  have hmem := hs E he _ (union_subset_union hd inter_subset_left) hnew
  have hcount := union_count h (mem_powerset.mp (ha hmem)) (mem_powerset.mp (hb hf))
  have hh : C ∩ (D ∪ T ∩ E) = D := by
    rw [inter_union_distrib_left,inter_eq_right.mpr hd,
      disjoint_iff_inter_eq_empty.mp (h.mono_right inter_subset_left),union_empty]
  rw [hnew,hh,hmin] at hcount
  have hle := ht _ hmem F hf
  simp only [left,right] at *
  omega

/-- A shifted omission may move from the core into any vacant tail slot. -/
def moves (C T : Finset α) (A : Finset (Finset α)) :=
  ∀ E ∈ A, ∀ i ∈ C ∩ E, ∀ x ∈ T \ E, insert x (E.erase i) ∈ A

lemma encode_moves (h : Disjoint C T) (hm : moves C T A) :
    coreShift (A.image (left C T)) := by
  intro a ha hn x hx
  obtain ⟨E,he,rfl⟩ := mem_image.mp ha
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (C ∩ E).card from hn)
  have hh := hm E he i hi x hx
  have hxi : x ∉ C := fun hc => disjoint_left.mp h hc (mem_sdiff.mp hx).1
  have hit : i ∉ T := fun ht => disjoint_left.mp h (mem_inter.mp hi).1 ht
  have heq : C ∩ insert x (E.erase i) = (C ∩ E).erase i := by
    ext z
    by_cases hz : z = x
    · simp [hz,hxi]
    · simp [hz,and_left_comm]
  have heq' : T \ insert x (E.erase i) = (T \ E).erase x := by
    ext z
    by_cases hz : z = i
    · simp [hz,hit]
    · simp [hz,and_left_comm]
  exact mem_image.mpr ⟨_,hh,by simp only [left,heq,heq',card_erase_of_mem hi]⟩

theorem family_representation (h : Disjoint C T) (ha : A ⊆ (C ∪ T).powerset)
    (hb : B ⊆ (C ∪ T).powerset) (hs : symmetric C T A) (ht : budget K T A B)
    (hm : maximal C T K A B) (hk : K < C.card) (hmove : moves C T A) :
    let f := envelope (B.image (right C T)) K C.card
    A = decodeL C T (realized T C.card f) ∧
    B = decodeR C T (realized T C.card (fun Y => K-f Y)) := by
  have he := untruncate encodeR_valid hk (encode_moves h hmove) (truncated_test h ha hb hs ht)
  obtain ⟨hl,hr⟩ := representation encodeL_valid encodeR_valid he (saturated_of_maximal h ha hb hm)
  apply hm _ _ (filter_subset _ _) (filter_subset _ _) (decode_test h (dual_feasible envelope_steps))
  · intro E he
    exact mem_filter.mpr ⟨ha he,hl ▸ mem_image_of_mem (left C T) he⟩
  · intro E he
    exact mem_filter.mpr ⟨hb he,hr ▸ mem_image_of_mem (right C T) he⟩
end PT.Height

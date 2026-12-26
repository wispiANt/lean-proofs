module

public import FranklWangUniform.Fullness
public import FranklWangUniform.Reverse

@[expose] public section

namespace FranklWangUniform
open Finset
variable {p : EndpointParameters}

theorem model_of_subset (T : TailData p) (he : T.H.card = (p.n-2).choose p.d)
    {W : Finset (Fin p.n)} {i : ℕ} (hw : W.card = 2+3*i)
    (h : ∀ A ∈ T.H, (A ∩ W).card ≤ i) : ComplementModel p.d T.H i := by
  let G := (layer p.n p.d).filter fun X => (X ∩ W).card ≤ i
  have sub : T.H ⊆ G := fun _ ha => mem_filter.mpr ⟨T.uniform ha,h _ ha⟩
  have hu : ThreeUnion G := by
    intro A ha B hb C hc
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    have h₃ := (mem_filter.mp hc).2
    have u := card_union_add_card_inter (A ∪ B ∪ C) W
    have e : (A ∪ B ∪ C) ∩ W = (A ∩ W) ∪ (B ∩ W) ∪ (C ∩ W) := by ext; simp; tauto
    rw [e] at u
    have hu := card_le_univ (A ∪ B ∪ C ∪ W)
    rw [Fintype.card_fin] at hu
    have := card_union_le (A ∩ W) (B ∩ W)
    have := card_union_le (A ∩ W ∪ B ∩ W) (C ∩ W)
    omega
  have hb := endpoint_bound sectionBudget missingSetCount
    (summed_surplus_of_nonneg pointwiseSurplus doubleSectionSurplus) p (filter_subset _ _) hu
  exact ⟨W,hw,eq_of_subset_of_card_le sub (hb.trans_eq he.symm)⟩

namespace TailData
variable (T : TailData p) {A W : Finset (Fin p.n)}

theorem separate (ha : A ∈ T.H) (hz : T.double = ∅) :
    A ⊆ T.tail ∨ ∃ x ∈ T.single, A = insert T.first x ∨ A = insert T.second x := by
  have ca := mem_layer.mp (T.uniform ha)
  by_cases h₁ : T.first ∈ A
  · by_cases h₂ : T.second ∈ A
    · have h := mem_erase.mpr ⟨T.first_ne_second.symm,h₂⟩
      have e : (A.erase T.first).erase T.second ∈ T.double := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
        · intro i hi
          obtain ⟨hne,hi⟩ := mem_erase.mp hi
          exact T.mem_tail.mpr ⟨(mem_erase.mp hi).1,hne⟩
        · rw [card_erase_of_mem h,card_erase_of_mem h₁,ca]; omega
        rwa [insert_erase h,insert_erase h₁]
      simp [hz] at e
    refine .inr ⟨A.erase T.first,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      T.shifted A ha T.first T.second T.first_lt_second h₁ h₂⟩,.inl (insert_erase h₁).symm⟩
    · intro j hj
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      exact T.mem_tail.mpr ⟨hn,fun e => h₂ (e ▸ hj)⟩
    rw [card_erase_of_mem h₁,ca]
  by_cases h₂ : T.second ∈ A
  · refine .inr ⟨A.erase T.second,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      by rwa [insert_erase h₂]⟩,.inr (insert_erase h₂).symm⟩
    · intro j hj
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      exact T.mem_tail.mpr ⟨fun e => h₁ (e ▸ hj),hn⟩
    rw [card_erase_of_mem h₂,ca]
  exact .inl fun _ h => T.mem_tail.mpr ⟨fun e => h₁ (e ▸ h),fun e => h₂ (e ▸ h)⟩

theorem pure_meets (ha : A ∈ T.H) (sa : A ⊆ T.tail)
    (hl : 3 ≤ p.l) (cw : W.card = 3) (sw : W ⊆ T.tail)
    (all : ∀ x ∈ T.single, T.Core (T.tail \ x) W)
    (hf : T.single = (T.tail \ W).powersetCard (p.d-1)) : (A ∩ W).card ≤ 1 := by
  by_contra! hn
  have ca := mem_layer.mp (T.uniform ha)
  have hu := card_union_add_card_inter A W
  have h := T.tail_card
  have hn' : p.n = p.d+p.l+p.d+1 := rfl
  obtain ⟨x,sx,cx⟩ := exists_subset_card_eq (show p.d-1 ≤ (T.tail \ (A ∪ W)).card by
    rw [card_sdiff_of_subset (union_subset sa sw)]; omega)
  have hx : x ∈ T.single := by
    rw [hf]
    exact mem_powersetCard.mpr ⟨fun j hj => mem_sdiff.mpr ⟨(mem_sdiff.mp (sx hj)).1,
      fun e => (mem_sdiff.mp (sx hj)).2 (mem_union_right _ e)⟩,cx⟩
  have s : A ⊆ T.tail \ x := fun j hj => mem_sdiff.mpr ⟨sa hj,fun e =>
    (mem_sdiff.mp (sx e)).2 (mem_union_left _ hj)⟩
  exact hn.not_ge (((all x hx).2.2 A (mem_powersetCard.mpr ⟨s,ca⟩)).mp
    (T.mem_legal_iff.mpr ⟨A,ha,sa,ca,Subset.rfl⟩))

end TailData

theorem shiftedEndpointEquality : ShiftedEndpointEquality := by
  intro p T he
  have hz := (tightness_of_shifted_maximum T missingSetCount localScoreBound doubleSectionSurplus he).1
  by_cases hn : T.single.Nonempty
  swap
  · left
    apply model_of_subset T he (W := {T.first,T.second}) (card_pair T.first_ne_second)
    intro A ha
    rcases T.separate ha hz with sa|⟨x,hx,_⟩
    · rw [show A ∩ {T.first,T.second} = ∅ from disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun _ h => (mem_sdiff.mp (sa h)).2)]
      exact le_rfl
    exact (hn ⟨x,hx⟩).elim
  obtain ⟨ht,W,cw,sw,all⟩ := T.common_core he hn
  have hf := T.fullness he hn ht cw sw all
  have hn₁ : T.first ∉ W := fun h => (T.mem_tail.mp (sw h)).1 rfl
  have hn₂ : T.second ∉ W := fun h => (T.mem_tail.mp (sw h)).2 rfl
  refine .inr ⟨ht,model_of_subset T he (W := insert T.first (insert T.second W)) ?_ ?_⟩
  · rw [card_insert_of_notMem (by simp [T.first_ne_second,hn₁]),card_insert_of_notMem hn₂,cw]
  intro A ha
  rcases T.separate ha hz with sa|⟨x,hx,eq⟩
  · have a : T.first ∉ A := fun h => (T.mem_tail.mp (sa h)).1 rfl
    have b : T.second ∉ A := fun h => (T.mem_tail.mp (sa h)).2 rfl
    rw [inter_insert_of_notMem a,inter_insert_of_notMem b]
    exact T.pure_meets ha sa (TailData.tie_large ht) cw sw all hf
  have sx := (mem_powersetCard.mp ((T.single_outside all) hx)).1
  have e : x ∩ insert T.first (insert T.second W) = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    apply disjoint_left.mpr
    intro j hj
    obtain ⟨h,h'⟩ := mem_sdiff.mp (sx hj)
    simp [(T.mem_tail.mp h).1,(T.mem_tail.mp h).2,h']
  rcases eq with rfl|rfl <;> rw [insert_inter_of_mem (by simp),e] <;> simp

/-- The bound and the classification of maximizers, including attainment. -/
theorem main : MainBound ∧ MainEquality :=
  main_of_score_and_rigidity localScoreBound shiftedEndpointEquality endpointShiftReversal

theorem mainEquality : MainEquality := main.2

end FranklWangUniform

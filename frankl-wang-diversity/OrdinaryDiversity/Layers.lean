module

public import OrdinaryDiversity.Ratio

@[expose] public section

open Finset
namespace FranklWang
variable {n t : ℕ} {F : Family n}

theorem ekr_limit (hf : intersecting F) (ht : 0 < t) (hn : 2*t ≤ n) :
    #(up F t)*n ≤ n.choose t*t := by
  have h : (up F t : Set (Finset (Fin n))).Intersecting := by
    intro A h B g d
    obtain ⟨i,ha,hb⟩ := up_intersecting hf A h B g
    exact disjoint_left.mp d ha hb
  have bound := erdos_ko_rado h up_uniform (by omega : t ≤ n/2)
  have eq := Nat.add_one_mul_choose_eq (n-1) (t-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel ht] at eq
  rw [← eq,mul_comm]
  exact Nat.mul_le_mul_left _ bound

theorem complement_limit (hf : intersecting F) (hn : t ≤ n) :
    #(up F t) + #(up F (n-t)) ≤ n.choose t := by
  have dis : Disjoint (up F t) (up F (n-t)).compls := by
    apply disjoint_left.mpr
    intro A h g
    obtain ⟨_,_,B,hb,hba⟩ := mem_filter.mp h
    obtain ⟨_,_,C,hc,hca⟩ := mem_filter.mp (mem_compls.mp g)
    obtain ⟨x,hx,hy⟩ := hf B hb C hc
    exact mem_compl.mp (hca hy) (hba hx)
  have sub : up F t ∪ (up F (n-t)).compls ⊆ powersetCard t univ := by
    intro A h
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rcases mem_union.mp h with g | g
    · exact up_uniform A g
    have e := up_uniform _ (mem_compls.mp g)
    rw [card_compl,Fintype.card_fin] at e
    have a := card_le_univ A
    rw [Fintype.card_fin] at a
    omega
  have := card_le_card sub
  rwa [card_union_of_disjoint dis,card_compls,card_powersetCard,card_univ,Fintype.card_fin] at this

def layer (F : Family n) (t : ℕ) (U : Finset (Fin n)) := (up F t).filter fun A => A ⊆ U

theorem layer_delete (i : Fin n) :
    layer F t (univ.erase i) = avoiding (up F t) i := by
  ext X
  simp only [layer,avoiding,mem_filter]
  have eq : X ⊆ univ.erase i ↔ i ∉ X :=
    ⟨fun h g => notMem_erase i univ (h g),fun g x h =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩⟩
  rw [eq]

/-- Monotonicity for a general restricted ground set, including each
deletion separately. -/
theorem layer_monotone (U : Finset (Fin n)) :
    #(layer F t U)*(#U-t) ≤ #(layer F (t+1) U)*(t+1) := by
  let rel : Finset (Fin n) → Finset (Fin n) → Prop := fun A B => B ⊆ A
  let inst : DecidableRel rel := fun A B => inferInstanceAs (Decidable (B ⊆ A))
  apply card_mul_le_card_mul' rel
  · intro B h
    obtain ⟨hm,hs⟩ := mem_filter.mp h
    have hc := up_uniform B hm
    obtain ⟨_,_,X,hx,hb⟩ := mem_filter.mp hm
    have eq : #(U \ B) = #U-t := by rw [card_sdiff_of_subset hs,hc]
    rw [← eq]
    apply card_le_card_of_injOn (fun i => insert i B)
    · intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      apply (mem_bipartiteBelow _).mpr
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,X,hx,hb.trans
        (subset_insert _ _)⟩,insert_subset hi hs⟩,subset_insert _ _⟩
      rw [card_insert_of_notMem hn,hc]
    intro i hi j hj e
    change insert i B = insert j B at e
    have h : i ∈ insert j B := e ▸ mem_insert_self i B
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hi).2
  intro A ha
  have hc := up_uniform A (mem_filter.mp ha).1
  rw [← hc,← card_image_of_injOn A.erase_injOn]
  apply card_le_card
  intro B hb
  obtain ⟨g,hba⟩ := (mem_bipartiteAbove rel).mp hb
  have e := up_uniform B (mem_filter.mp g).1
  change B ⊆ A at hba
  obtain ⟨i,hi,rfl⟩ := exists_eq_insert_iff.mpr ⟨hba,by omega⟩
  exact mem_image.mpr ⟨i,mem_insert_self _ _,erase_insert hi⟩

theorem deletion_average (hu : uniform F t) :
    ∑ i : Fin n, #(avoiding F i) = #F*(n-t) := by
  calc
    _ = ∑ i : Fin n, ∑ A ∈ F, if i ∉ A then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [avoiding]
    _ = ∑ A ∈ F, #(Aᶜ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [← sum_filter]
      simp [show univ.filter (fun i => i ∉ A) = Aᶜ by ext; simp]
    _ = _ := by
      rw [sum_congr rfl (g := fun _ => n-t) (fun A h => by
        rw [card_compl,Fintype.card_fin,hu A h])]
      simp

end FranklWang

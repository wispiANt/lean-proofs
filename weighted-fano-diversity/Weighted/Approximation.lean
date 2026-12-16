module

public import Weighted.Stops

@[expose] public section
open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {F G P Q : Family n} {S T R : PointSet n}

lemma Witness.link (p : Scale n k C) (size : ∀ X ∈ F, #X = k)
    (w : Witness k F S P) (d : Disjoint S T) (t : #T ≤ 3) (sm : #S < 3) :
    ∃ G, Large k (k-#S) (S ∪ T)ᶜ G ∧ Cap G ∧
      ∀ X ∈ G, ∃ Y ∈ F, Y ∩ (S ∪ T) = S ∧ Y \ (S ∪ T) = X := by
  obtain ⟨D,s,g,_,h⟩ := w.clean d t
  obtain ⟨b,c⟩ := h sm
  have f : D ⊆ F := s.trans w.sub
  obtain ⟨e,l⟩ := section_image (F := D) (k := k) (fun X x => size X (f x)) (S ∪ T) S
  have eq : sectionAt D (S ∪ T) S = D := filter_true_of_mem g
  rw [eq] at e l
  let G := D.image fun X => X \ (S ∪ T)
  have := p.rank
  have := w.pos
  refine ⟨G,⟨l,Nat.sub_le ..,?_,by rw [show #G = #D from e]; exact b,by intro; omega⟩,?_,?_⟩
  · rw [card_compl,Fintype.card_fin]
    have u := card_le_card (subset_union_left : S ⊆ S ∪ T)
    have z : #(S ∪ T) ≤ n := by simpa using card_le_univ (S ∪ T)
    omega
  · intro i
    rw [show #G = #D from e]
    by_cases m : i ∈ S
    · have emp : G.filter (fun X => i ∈ X) = ∅ := by
        apply filter_false_of_mem
        intro X x ix
        obtain ⟨Y,_,rfl⟩ := mem_image.mp x
        exact (mem_sdiff.mp ix).2 (mem_union_left _ m)
      rw [deg,emp,card_empty,mul_zero]; omega
    apply le_trans _ (c i m)
    apply Nat.mul_le_mul_left
    unfold deg G
    rw [filter_image]
    exact card_image_le.trans (card_le_card fun X hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_sdiff.mp (mem_filter.mp hx).2).1⟩)
  intro X x
  obtain ⟨Y,y,rfl⟩ := mem_image.mp x
  exact ⟨Y,f y,g _ y,rfl⟩

lemma Witness.intersect (p : Scale n k C) (size : ∀ X ∈ F, #X = k)
    (meet : Cross F F) (w : Witness k F S P) (v : Witness k F T Q) : ¬Disjoint S T := by
  intro d
  have a : #S < 3 := lt_of_le_of_ne w.small (v.avoid_contra p size meet w d.symm)
  have b : #T < 3 := lt_of_le_of_ne v.small (w.avoid_contra p size meet v d)
  obtain ⟨A,l,c,f⟩ := w.link p size d v.small a
  obtain ⟨B,r,e,g⟩ := v.link p size d.symm w.small b
  rw [union_comm T S] at r g
  apply observation p l r _ c e
  intro X x Y y dis
  obtain ⟨U,u,h,rfl⟩ := f X x
  obtain ⟨V,z,j,rfl⟩ := g Y y
  obtain ⟨i,iu,iv⟩ := not_disjoint_iff.mp (meet U u V z)
  by_cases m : i ∈ S ∪ T
  · have si : i ∈ S := h ▸ mem_inter.mpr ⟨iu,m⟩
    have ti : i ∈ T := j ▸ mem_inter.mpr ⟨iv,m⟩
    exact disjoint_left.mp d si ti
  exact disjoint_left.mp dis (mem_sdiff.mpr ⟨iu,m⟩) (mem_sdiff.mpr ⟨iv,m⟩)

theorem approximation (p : Scale n k C) (size : ∀ X ∈ F, #X = k)
    (meet : Cross F F) : ∃ H, Approx n k F H := by
  classical
  let H := univ.filter fun S => ∃ P, Witness k F S P
  have get : ∀ S ∈ H, ∃ P, Witness k F S P := fun _ h => (mem_filter.mp h).2
  refine ⟨H,⟨?_,?_,?_,?_⟩⟩
  · intro S s T t
    obtain ⟨P,w⟩ := get S s
    obtain ⟨Q,v⟩ := get T t
    exact w.intersect p size meet v
  · intro S s
    obtain ⟨P,w⟩ := get S s
    exact w.small
  · intro S s
    obtain ⟨P,w⟩ := get S s
    exact w.heavy
  by_contra! e
  obtain ⟨S,P,w,sub⟩ := find_witness p size meet
    (show residue F H ⊆ F from fun _ m => (mem_residue.mp m).1) e.le
  have b := w.big
  have l := w.pos
  have u := w.small
  have := p.posB
  have pos : 0 < #P := by interval_cases #S <;> norm_num [cutoff] at b <;> omega
  obtain ⟨X,x⟩ := card_pos.mp pos
  exact (mem_residue.mp (sub x)).2
    ⟨S,mem_filter.mpr ⟨mem_univ _,P,w⟩,w.through _ x⟩
end Weighted

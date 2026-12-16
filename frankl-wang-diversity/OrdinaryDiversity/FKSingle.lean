module

public import OrdinaryDiversity.Sections

@[expose] public section

open Finset
namespace FranklWang
variable {n t : ℕ} {F : Family n} {a b c d : Fin n}

theorem single_obstruction (hu : uniform F t) (hf : intersecting F)
    (hk : 4 ≤ t) (hn : 2*t < n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    min #(exclusive (exclusive F a b) c d) #(exclusive (exclusive F b a) d c) ≤
      (n-5).choose (t-3) := by
  let T : Finset (Fin n) := {a,b,c,d}
  let U := Tᶜ
  let r := n-t-2
  let l := t-2
  let G := exclusive (exclusive F a b) c d
  let H := exclusive (exclusive F b a) d c
  let C := G.image (fun A => U \ A)
  let B := H.image (fun A => A \ T)
  have ht : #T = 4 := by simp [T,hab,hac,had,hbc,hbd,hcd]
  have hc : #U = n-4 := by simp [U,card_compl,ht]
  have g (X : Finset (Fin n)) (hx : X ∈ G) : X ∈ F ∧ X ∩ T = {a,c} := by
    simp [G,exclusive] at hx
    refine ⟨hx.1.1,?_⟩
    ext; simp [T]; grind
  have h (X : Finset (Fin n)) (hx : X ∈ H) : X ∈ F ∧ X ∩ T = {b,d} := by
    simp [H,exclusive] at hx
    refine ⟨hx.1.1,?_⟩
    ext; simp [T]; grind
  have hsize : Set.Sized r (C : Set (Finset (Fin n))) := by
    intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,he⟩ := g A ha
    have eq : U \ A = U \ (A \ T) := by ext; simp [U]; tauto
    have ha := card_inter_add_card_sdiff A T
    rw [he,hu A hm] at ha
    simp [hac] at ha
    rw [eq,card_sdiff_of_subset (show A \ T ⊆ U from
      fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2),hc]
    unfold r
    omega
  have card : #C = #G := by
    apply card_image_of_injOn
    intro A p X q e
    change U \ A = U \ X at e
    have f := (g A p).2.trans (g X q).2.symm
    ext x
    have he := Finset.ext_iff.mp f x
    have hg := Finset.ext_iff.mp e x
    simp [U] at he hg
    tauto
  have cardB : #B = #H := by
    apply card_image_of_injOn
    intro A p X q e
    change A \ T = X \ T at e
    have f := (h A p).2.trans (h X q).2.symm
    ext x
    have he := Finset.ext_iff.mp f x
    have hg := Finset.ext_iff.mp e x
    simp at he hg
    tauto
  have incl : shadow^[r-l] C ∪ B ⊆ powersetCard l U := by
    intro X hx
    apply mem_powersetCard.mpr
    rcases mem_union.mp hx with gg | gg
    · obtain ⟨Y,hy,hxy,heq⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp gg
      have hy' := hsize hy
      have hx' : #X = l := by unfold r l at *; omega
      obtain ⟨A,_,rfl⟩ := mem_image.mp hy
      exact ⟨hxy.trans sdiff_subset,hx'⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp gg
    obtain ⟨hm,he⟩ := h A ha
    have ha := card_inter_add_card_sdiff A T
    rw [he,hu A hm] at ha
    simp [hbd] at ha
    exact ⟨fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2,by unfold l; omega⟩
  have dis : Disjoint (shadow^[r-l] C) B := by
    apply disjoint_left.mpr
    intro X hx m
    obtain ⟨Y,hy,hxy,_⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp m
    obtain ⟨x,p,q⟩ := hf A (g A ha).1 Z (h Z hz).1
    have nn : x ∉ T := by
      intro gg
      have ga : x ∈ A ∩ T := mem_inter.mpr ⟨p,gg⟩
      have gz : x ∈ Z ∩ T := mem_inter.mpr ⟨q,gg⟩
      rw [(g A ha).2] at ga
      rw [(h Z hz).2] at gz
      simp at ga gz
      grind
    exact (mem_sdiff.mp (hxy (mem_sdiff.mpr ⟨q,nn⟩))).2 p
  have ub := card_le_card incl
  rw [card_union_of_disjoint dis,cardB,card_powersetCard,hc] at ub
  change min #G #H ≤ _
  rw [min_le_iff]
  by_cases hsmall : #G ≤ (n-5).choose (t-3)
  · exact Or.inl hsmall
  right
  have big : (n-5).choose r ≤ #C := by
    rw [card,show r = n-5-(t-3) by unfold r; omega,Nat.choose_symm (by omega)]
    omega
  have kk := kruskal_katona_lovasz_form (i := r-l) (by omega)
    (by unfold r; omega) (by omega) hsize big
  rw [show r-(r-l) = l by unfold r l; omega] at kk
  have eq := Nat.choose_succ_left (n-5) l (by unfold l; omega)
  rw [show n-5+1 = n-4 by omega, show l-1 = t-3 by unfold l; omega] at eq
  omega

end FranklWang

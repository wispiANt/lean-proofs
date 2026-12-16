module

public import Weighted.Plane

@[expose] public section
open Finset
namespace Weighted
variable {n : ℕ} {H : Family n} {x y : Fin n}

def side (H : Family n) (y : Fin n) := H.filter (fun T => y ∉ T)

lemma side_mem {T : PointSet n} : T ∈ side H y ↔ T ∈ H ∧ y ∉ T := mem_filter

lemma forced_point (h : Cross H H) (small : ∀ T ∈ H, #T ≤ 3)
    (cover : ∀ T ∈ H, x ∈ T ∨ y ∈ T)
    (big : 5 ≤ #(side H y)) (sizes : ∀ T ∈ side H y, #T = 3)
    (other : (side H x).Nonempty) :
    ∃ z, x ≠ z ∧ y ≠ z ∧ ∀ T ∈ side H x, z ∈ T := by
  have narrow : ∀ U ∈ side H x, ∃ a b, a ≠ x ∧ b ≠ x ∧ a ≠ y ∧ b ≠ y ∧ a ∈ U ∧ b ∈ U ∧
      ∀ T ∈ side H y, a ∈ T ∨ b ∈ T := by
    intro U hu
    obtain ⟨u,xu⟩ := side_mem.mp hu
    have yu := (cover U u).resolve_left xu
    let V := U.erase y
    have v : #V ≤ 2 := by unfold V; rw [card_erase_of_mem yu]; have := small U u; omega
    have hit : ∀ T ∈ side H y, ∃ a ∈ V, a ∈ T := by
      intro T ht
      obtain ⟨t,yt⟩ := side_mem.mp ht
      obtain ⟨i,iu,it⟩ := not_disjoint_iff.mp (h _ u _ t)
      exact ⟨i,mem_erase.mpr ⟨by grind,iu⟩,it⟩
    have ne : V.Nonempty := by
      obtain ⟨T,ht⟩ := card_pos.mp (by omega : 0 < #(side H y))
      obtain ⟨i,hi,-⟩ := hit T ht
      exact ⟨i,hi⟩
    have m : ∃ a b, V = {a,b} := by
      rcases (by have := card_pos.mpr ne; omega : #V = 1 ∨ #V = 2) with e|e
      · obtain ⟨a,ea⟩ := card_eq_one.mp e
        exact ⟨a,a,by simp [ea]⟩
      obtain ⟨a,b,_,ea⟩ := card_eq_two.mp e
      exact ⟨a,b,ea⟩
    obtain ⟨a,b,e⟩ := m
    have inV : ∀ i ∈ V, i ≠ x ∧ i ≠ y := by
      intro i hi
      obtain ⟨iy,iu⟩ := mem_erase.mp hi
      exact ⟨by grind,iy⟩
    have ma := inV a (by rw [e]; simp)
    have mb := inV b (by rw [e]; simp)
    refine ⟨a,b,ma.1,mb.1,ma.2,mb.2,mem_of_mem_erase (show a ∈ V by rw [e]; simp),
      mem_of_mem_erase (show b ∈ V by rw [e]; simp),?_⟩
    intro T ht
    obtain ⟨i,iv,it⟩ := hit T ht
    simp only [e,mem_insert,mem_singleton] at iv
    grind
  obtain ⟨U,hu⟩ := other
  obtain ⟨a,b,ax,bx,ay,by',_,_,hit⟩ := narrow U hu
  let A := side H y
  have le : #A ≤ deg A a + deg A b := by
    unfold deg
    rw [card_eq_sum_ones,card_filter,card_filter,← sum_add_distrib]
    exact sum_le_sum fun T ht => by have := hit T ht; split_ifs <;> simp_all
  obtain ⟨z,zx,zy,high⟩ : ∃ z, z ≠ x ∧ z ≠ y ∧ 3 ≤ deg A z := by
    change 5 ≤ #A at big
    by_cases m : 3 ≤ deg A a
    · exact ⟨a,ax,ay,m⟩
    exact ⟨b,bx,by',by omega⟩
  refine ⟨z,zx.symm,zy.symm,?_⟩
  intro T ht
  by_contra zt
  obtain ⟨c,d,cx,dx,_,_,ct,dt,g⟩ := narrow T ht
  have sub : (A.filter fun S => z ∈ S) ⊆ ({{x,z,c},{x,z,d}} : Family n) := by
    intro S hs
    obtain ⟨s,zs⟩ := mem_filter.mp hs
    obtain ⟨sh,ys⟩ := side_mem.mp s
    have xs := (cover _ sh).resolve_right ys
    have eq : ∀ i ∈ T, i ≠ x → i ∈ S → S = {x,z,i} := by
      intro i it ix is'
      symm
      apply eq_of_subset_of_card_le (by intro j hj; simp only [mem_insert,mem_singleton] at hj; grind)
      rw [sizes _ s]
      exact (card_eq_three.mpr ⟨x,z,i,zx.symm,ix.symm,by grind,rfl⟩).ge
    rw [mem_insert,mem_singleton]
    exact (g S s).imp (eq _ ct cx) (eq _ dt dx)
  exact (by omega : ¬ 3 ≤ 2) (high.trans ((card_le_card sub).trans card_le_two))

lemma triangle_of_cover (h : Cross H H) (size : ∀ T ∈ H, #T = 3)
    (cover : ∀ T ∈ H, x ∈ T ∨ y ∈ T)
    (big : ∀ i, 5 ≤ #(side H i)) :
    ∃ z, x ≠ z ∧ y ≠ z ∧ ∀ T ∈ H, x ∉ T ∨ y ∉ T → z ∈ T := by
  have small := fun T ht => (size T ht).le
  have sizes := fun i T (ht : T ∈ side H i) => size T (side_mem.mp ht).1
  have ne := fun i => card_pos.mp (show 0 < #(side H i) by have := big i; omega)
  obtain ⟨z,xz,yz,hz⟩ := forced_point h small cover (big y) (sizes y) (ne x)
  refine ⟨z,xz,yz,?_⟩
  intro T ht m
  rcases m with xt|yt
  · exact hz T (side_mem.mpr ⟨ht,xt⟩)
  by_contra zt
  have xt := (cover _ ht).resolve_right yt
  have sub : side H x ⊆ (T.erase x).image (fun i => {y,z,i}) := by
    intro S hs
    obtain ⟨s,xs⟩ := side_mem.mp hs
    have ys := (cover _ s).resolve_left xs
    have zs := hz _ hs
    obtain ⟨i,it,is'⟩ := not_disjoint_iff.mp (h _ ht _ s)
    refine mem_image.mpr ⟨i,mem_erase.mpr ⟨by grind,it⟩,?_⟩
    apply eq_of_subset_of_card_le (by intro j hj; simp only [mem_insert,mem_singleton] at hj; grind)
    rw [size _ s]
    exact (card_eq_three.mpr ⟨y,z,i,yz,by grind,by grind,rfl⟩).ge
  have := (big x).trans ((card_le_card sub).trans card_image_le)
  rw [card_erase_of_mem xt,size _ ht] at this
  omega
end Weighted

module

public import FK.Basic

@[expose] public section

open Finset
namespace FK

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- A link may have matching number less than two. A disjoint partner for
one edge then suffices to extend it to an admissible family. -/
theorem extend_or_cover (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hu : ∀ X ∈ F, X.card = k) (h : EMC.NoThree F) :
    (∃ G, F ⊆ G ∧ Admissible k G) ∨
    ∃ a b : Fin n, a ≠ b ∧ ∀ X ∈ F, a ∈ X ∨ b ∈ X := by
  by_cases he : ∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ F, Disjoint X T
  · left
    by_cases ht : ∃ X ∈ F, ∃ Y ∈ F, Disjoint X Y
    · exact ⟨F,Subset.rfl,hu,h,ht,he⟩
    obtain ⟨A,ha,_⟩ := he ∅ (by simp)
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show k ≤ (univ \ A).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hu A ha]
      omega)
    have d : Disjoint B A := Disjoint.mono_left hb sdiff_disjoint
    have db : ¬ Disjoint B B := by simpa using (card_pos.mp (show 0 < B.card by omega)).ne_empty
    refine ⟨insert B F,subset_insert _ _,?_,?_,⟨B,mem_insert_self _ _,A,mem_insert_of_mem ha,d⟩,?_⟩
    · intro X hx
      rcases mem_insert.mp hx with rfl|hx
      · exact hc
      exact hu X hx
    · rintro ⟨X,hx,Y,hy,Z,hz,dxy,dxz,dyz⟩
      have hh : ∀ P ∈ F, ∀ Q ∈ F, ¬ Disjoint P Q :=
        fun P hp Q hq dp => ht ⟨P,hp,Q,hq,dp⟩
      simp only [mem_insert] at hx hy hz
      grind
    · intro T ht
      obtain ⟨X,hx,hd⟩ := he T ht
      exact ⟨X,mem_insert_of_mem hx,hd⟩
  · right
    push Not at he
    obtain ⟨T,ht,he⟩ := he
    obtain ⟨S,hS,_,hc⟩ := exists_subsuperset_card_eq (subset_univ T) ht
      (by rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    refine ⟨a,b,hab,fun X hx => ?_⟩
    by_contra! hd
    exact he X hx (Disjoint.mono_right hS (by simp [hd.1,hd.2]))

end FK

module

public import FK.WitnessBase

@[expose] public section

open Finset UniformEMC
namespace FK.Witness

variable {n k : ℕ} {a b : Fin n} {F : Fam n}

theorem mass_union (F : Fam n) (k : ℕ) (a b : Fin n) (U V : Fam n) :
    mass F k a b U + mass F k a b V ≤ mass F k a b (U ∪ V) + 2*(U ∩ V).card := by
  have aux (M : Fam n) : (M ∩ U).card + (M ∩ V).card ≤
      (M ∩ (U ∪ V)).card + (U ∩ V).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card (by grind)) (card_le_card (by grind))
  unfold mass
  have := aux (missing F k a b)
  have := aux (missing F k b a)
  omega

namespace Data

variable (h : Data F k a b) {X Y Z : Finset (Fin n)} {d : ℕ}

include h

theorem overlap (hx : X ∈ dPart F a b) (hy : Y ∈ dPart F a b) (dist : d ≤ (Y \ X).card) :
    (region k a b X ∩ region k a b Y).card ≤ (2*k-1-d).choose (k-1) := by
  have s : Y \ X ⊆ space a b X := by
    obtain ⟨_,ay,by'⟩ := mem_dPart.mp hy
    intro y hy
    obtain ⟨yy,yx⟩ := mem_sdiff.mp hy
    have na : y ≠ a := by grind
    have nb : y ≠ b := by grind
    simp [space,na,nb,yx]
  have sub : region k a b X ∩ region k a b Y ⊆
      (space a b X \ (Y \ X)).powersetCard (k-1) := by
    intro A ha
    obtain ⟨ax,ay⟩ := mem_inter.mp ha
    obtain ⟨t,c⟩ := mem_powersetCard.mp ax
    have dy := subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp ay).1
    rw [disjoint_insert_right,disjoint_insert_right] at dy
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨t,dy.2.2.mono_right sdiff_subset⟩,c⟩
  refine (card_le_card sub).trans ?_
  rw [card_powersetCard,card_sdiff_of_subset s,h.size hx]
  exact Nat.choose_le_choose _ (by omega)

theorem two (hx : X ∈ dPart F a b) (hy : Y ∈ dPart F a b) (dist : d ≤ (Y \ X).card) :
    (2*k-1).choose (k-1) ≤ (dPart F a b).card + 2*(2*k-1-d).choose (k-1) := by
  have := h.local_le hx
  have := h.local_le hy
  have := h.overlap hx hy dist
  have := mass_union F k a b (region k a b X) (region k a b Y)
  have := mass_le F k a b (region k a b X ∪ region k a b Y)
  have := h.upper
  omega

theorem three (hx : X ∈ dPart F a b) (hy : Y ∈ dPart F a b) (hz : Z ∈ dPart F a b)
    (d₁ : d ≤ (Y \ X).card) (d₂ : d ≤ (Z \ X).card) (d₃ : d ≤ (Z \ Y).card) :
    2*(2*k-1).choose (k-1) + 2 ≤ (dPart F a b).card + 6*(2*k-1-d).choose (k-1) := by
  let U := region k a b X
  let V := region k a b Y
  let W := region k a b Z
  have i : ((U ∪ V) ∩ W).card ≤ (U ∩ W).card + (V ∩ W).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have := h.local_le hx
  have := h.local_le hy
  have := h.local_le hz
  have := h.overlap hx hy d₁
  have := h.overlap hx hz d₂
  have := h.overlap hy hz d₃
  have := mass_union F k a b U V
  have := mass_union F k a b (U ∪ V) W
  have := mass_le F k a b (U ∪ V ∪ W)
  have := h.upper
  dsimp only [U,V,W] at *
  omega

end Data
end FK.Witness

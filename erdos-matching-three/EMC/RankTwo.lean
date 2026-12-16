module

public import EMC.Induction

@[expose] public section

/-! Rank two on seven points, by shifting three prescribed edges. -/

open Finset UniformEMC
namespace EMC
namespace RankTwo

variable {F : Finset (Finset (Fin 7))}

private theorem edge {X : Finset (Fin 7)} (hc : X.card = 2) :
    ∃ a b : Fin 7, a < b ∧ X = {a,b} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  rcases hab.lt_or_gt with h|h
  · exact ⟨a,b,h,rfl⟩
  exact ⟨b,a,h,pair_comm _ _⟩

private theorem lower (hs : Shifted F) {a b i j : Fin 7}
    (h : {a,b} ∈ F) (hab : a < b) (hij : i < j) (hia : i ≤ a) (hjb : j ≤ b) :
    {i,j} ∈ F := by
  have hib := hia.trans_lt hab
  have h₁ : {i,b} ∈ F := by
    rcases hia.eq_or_lt with rfl|hlt
    · exact h
    have hu := hs _ h i a hlt (mem_insert_self _ _) (by simp [hlt.ne,hib.ne])
    rwa [erase_insert (by simp [hab.ne])] at hu
  rcases hjb.eq_or_lt with rfl|hlt
  · exact h₁
  rw [pair_comm] at h₁ ⊢
  have hv := hs _ h₁ j b hlt (mem_insert_self _ _) (by simp [hlt.ne,hij.ne'])
  rwa [erase_insert (by simp [hib.ne'])] at hv

/-- Eleven edges cannot all lie among the first five points. -/
private theorem first (hs : Shifted F) (hu : ∀ X ∈ F, X.card = 2) (hc : 11 ≤ F.card) :
    {0,5} ∈ F := by
  by_contra hf
  have hsub : F ⊆ layer 2 (Iio (5 : Fin 7)) := by
    intro X hX
    refine mem_powersetCard.mpr ⟨?_,hu _ hX⟩
    obtain ⟨a,b,hab,rfl⟩ := edge (hu _ hX)
    have hb : b < 5 := lt_of_not_ge fun h => hf (lower hs hX hab (by decide) (by omega) h)
    exact insert_subset (mem_Iio.mpr (hab.trans hb)) (singleton_subset_iff.mpr (mem_Iio.mpr hb))
  have ht := hc.trans (card_le_card hsub)
  rw [layer, card_powersetCard, show (Iio (5 : Fin 7)).card = 5 by decide] at ht
  exact (by decide : ¬ 11 ≤ Nat.choose 5 2) ht

/-- Without {1,4} there are at most six edges at 0 and three other edges. -/
private theorem second (hs : Shifted F) (hu : ∀ X ∈ F, X.card = 2) (hc : 11 ≤ F.card) :
    {1,4} ∈ F := by
  by_contra hf
  let A := (univ.erase (0 : Fin 7)).image (fun b => ({0,b} : Finset (Fin 7)))
  let B := layer 2 (Ioo (0 : Fin 7) 4)
  have hsub : F ⊆ A ∪ B := by
    intro X hX
    obtain ⟨a,b,hab,rfl⟩ := edge (hu _ hX)
    by_cases ha : a = 0
    · subst a
      exact mem_union_left _ (mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.ne',mem_univ _⟩,rfl⟩)
    have hb : b < 4 := lt_of_not_ge fun h => hf (lower hs hX hab (by decide) (by omega) h)
    have ha' : 0 < a := by omega
    exact mem_union_right _ (mem_powersetCard.mpr
      ⟨insert_subset (mem_Ioo.mpr ⟨ha',hab.trans hb⟩)
        (singleton_subset_iff.mpr (mem_Ioo.mpr ⟨ha'.trans hab,hb⟩)),hu _ hX⟩)
  have hA : A.card ≤ 6 := card_image_le.trans (by decide)
  have hB : B.card = 3 := by
    rw [show B = layer 2 (Ioo (0 : Fin 7) 4) from rfl,layer,card_powersetCard,
      show (Ioo (0 : Fin 7) 4).card = 3 by decide]
    decide
  have ht := hc.trans ((card_le_card hsub).trans (card_union_le _ _))
  omega

end RankTwo

/-- The critical rank-two bound including its equality case. -/
theorem rank_two : StarBound 7 2 := by
  apply starBound_of_shifted (by decide) (by decide)
  intro F hs hu h hc
  have h₀ := RankTwo.first hs hu hc
  have h₁ := RankTwo.second hs hu hc
  have h₂ : ({2,3} : Finset (Fin 7)) ∉ F := fun hm =>
    noThree_of_uniform (by decide) hu h ⟨_,h₀,_,h₁,_,hm,by decide,by decide,by decide⟩
  refine ⟨0,1,by decide,eq_of_subset_of_card_le ?_ (by rw [card_starU _ (by decide)]; exact hc)⟩
  intro X hX
  refine mem_starU.mpr ⟨hu _ hX,?_⟩
  obtain ⟨a,b,hab,rfl⟩ := RankTwo.edge (hu _ hX)
  by_cases ha : 2 ≤ a
  · exact (h₂ (RankTwo.lower hs hX hab (by decide) ha (by omega))).elim
  simp only [mem_insert,mem_singleton]
  omega

end EMC

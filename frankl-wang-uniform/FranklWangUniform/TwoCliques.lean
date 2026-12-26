module

public import FranklWangUniform.SevenStar

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {n : ℕ} {Q A B T W X : Finset (Fin n)} {F : Family n}

theorem common_or_inside {k : ℕ} (hc : X.card = k+1)
    (ha : k ≤ (X ∩ A).card) (hb : k ≤ (X ∩ B).card) (ht : (X ∩ (A ∩ B)).card < k) :
    X ⊆ A ∪ B ∧ (X ∩ (A ∩ B)).card + 1 = k := by
  have e := card_union_add_card_inter (X ∩ A) (X ∩ B)
  have e₁ : (X ∩ A) ∪ (X ∩ B) = X ∩ (A ∪ B) := by ext; simp; tauto
  have e₂ : (X ∩ A) ∩ (X ∩ B) = X ∩ (A ∩ B) := by ext; simp; tauto
  rw [e₁,e₂] at e
  have h := card_le_card (inter_subset_left (s₁ := X) (s₂ := A ∪ B))
  exact ⟨inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega)),by omega⟩

theorem core_size (ha : A ∈ cliqueLayer Q 3 F) (hb : B ∈ cliqueLayer Q 3 F)
    (hi : PairwiseIntersecting 1 F) (hne : A ≠ B) :
    (A ∩ B).card = 3 ∧ (A ∪ B).card = 5 ∧ A ∪ B ⊆ Q := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (mem_filter.mp ha).1
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp (mem_filter.mp hb).1
  have h := two_cliques hi hb ha
  have ht : (A ∩ B).card < 4 := by
    by_contra! e
    exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have := card_union_add_card_inter A B
  exact ⟨by omega,by omega,union_subset sa sb⟩

def triFamily (Q T : Finset (Fin n)) :=
  (Q.powersetCard 3).filter fun X => 2 ≤ (X ∩ T).card

theorem tri_card (hq : Q.card = 7) (ht : T.card = 3) (hs : T ⊆ Q) :
    (triFamily Q T).card ≤ 13 := by
  have sub : triFamily Q T ⊆ insert T
      (((T.powersetCard 2) ×ˢ (Q \ T)).image (fun a => insert a.2 a.1)) := by
    intro X hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
    by_cases he : X = T
    · exact mem_insert.mpr (.inl he)
    have e : (X ∩ T).card = 2 := by
      by_contra hn
      exact he ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have c : (X \ T).card = 1 := by rw [card_sdiff,inter_comm]; omega
    obtain ⟨z,hz⟩ := card_eq_one.mp c
    have hz' := mem_sdiff.mp (show z ∈ X \ T by simp [hz])
    refine mem_insert_of_mem (mem_image.mpr ⟨(X ∩ T,z),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right,e⟩,mem_sdiff.mpr ⟨sx hz'.1,hz'.2⟩⟩,?_⟩)
    change insert z (X ∩ T) = X
    ext y
    have e : y ∈ X \ T ↔ y = z := by rw [hz,mem_singleton]
    simp only [mem_sdiff,mem_insert,mem_inter] at e ⊢
    tauto
  have e := (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  rw [card_product,card_powersetCard,card_sdiff_of_subset hs,hq,ht] at e
  exact e

theorem count_bad (hq : Q.card = 7) (ht : T.card = 3) (hw : W.card = 5)
    (hs : T ⊆ W) (hs' : W ⊆ Q) (hi : PairwiseIntersecting 1 F)
    (hb : ∀ X ∈ F ∩ Q.powersetCard 3, (X ∩ T).card < 2 →
      X ⊆ W ∧ (X ∩ T).card + 1 = 2) :
    (F ∩ Q.powersetCard 3).card + ((F ∩ Q.powersetCard 3) \ triFamily Q T).card ≤ 13 := by
  let G := F ∩ Q.powersetCard 3
  let D := G \ triFamily Q T
  let f (a : Finset (Fin n) × Fin n) := insert a.2 (T \ a.1)
  have bad (X) (hx : X ∈ D) : X ⊆ W ∧ (T \ X).card = 2 ∧ W \ (T \ X) = X := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp (mem_inter.mp h).2
    obtain ⟨s,c⟩ := hb X h (by
      by_contra! e; exact h' (mem_filter.mpr ⟨(mem_inter.mp h).2,e⟩))
    have e : (T \ X).card = 2 := by rw [card_sdiff]; omega
    refine ⟨s,e,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro y hy
      exact mem_sdiff.mpr ⟨s hy,fun h => (mem_sdiff.mp h).2 hy⟩
    rw [card_sdiff_of_subset (sdiff_subset.trans hs)]
    omega
  let C := (D ×ˢ (Q \ W)).image f
  have info (X) (hx : X ∈ D) (z) (hz : z ∈ Q \ W) :
      f (X,z) ∈ triFamily Q T ∧ f (X,z) ∉ G ∧
      f (X,z) ∩ W = T \ X ∧ f (X,z) \ W = {z} := by
    obtain ⟨s,c,_⟩ := bad X hx
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    have e : z ∉ T := fun h => hn (hs h)
    have ss : T \ X ⊆ W := sdiff_subset.trans hs
    change insert z (T \ X) ∈ _ ∧ insert z (T \ X) ∉ _ ∧ insert z (T \ X) ∩ W = _ ∧
      insert z (T \ X) \ W = _
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hz (ss.trans hs'),?_⟩,?_⟩,?_,?_,?_⟩
    · rw [card_insert_of_notMem (fun h => e (mem_sdiff.mp h).1),c]
    · rw [insert_inter_of_notMem e,inter_eq_left.mpr sdiff_subset,c]
    · intro h
      have hu := hi _ (mem_inter.mp (mem_sdiff.mp hx).1).1 _ (mem_inter.mp h).1
      rw [inter_insert_of_notMem (show z ∉ X from fun h => hn (s h))] at hu
      simp at hu
    · rw [insert_inter_of_notMem hn,inter_eq_left.mpr ss]
    · ext; simp; grind
  have inj : Set.InjOn f ↑(D ×ˢ (Q \ W)) := by
    rintro ⟨X,z⟩ hx ⟨Y,w⟩ hy he
    obtain ⟨hx,hz⟩ := mem_product.mp hx
    obtain ⟨hy,hw⟩ := mem_product.mp hy
    obtain ⟨_,_,e₁,e₂⟩ := info X hx z hz
    obtain ⟨_,_,e₃,e₄⟩ := info Y hy w hw
    rw [he,e₃] at e₁
    rw [he,e₄,singleton_inj] at e₂
    have e := (bad X hx).2.2
    rw [← e₁,(bad Y hy).2.2] at e
    exact Prod.ext e.symm e₂.symm
  have sub : C ⊆ triFamily Q T \ G := by
    intro A ha
    obtain ⟨⟨X,z⟩,h,rfl⟩ := mem_image.mp ha
    have u := info X (mem_product.mp h).1 z (mem_product.mp h).2
    exact mem_sdiff.mpr ⟨u.1,u.2.1⟩
  have e := card_le_card sub
  unfold C at e
  rw [card_image_of_injOn inj,card_product,card_sdiff_of_subset hs',hq,hw] at e
  have u := tri_card hq ht (hs.trans hs')
  change G.card + D.card ≤ 13
  unfold D at *
  rw [card_sdiff,card_sdiff,inter_comm (triFamily Q T)] at e
  rw [card_sdiff,inter_comm]
  have := card_le_card (inter_subset_left (s₁ := G) (s₂ := triFamily Q T))
  have := card_le_card (inter_subset_right (s₁ := G) (s₂ := triFamily Q T))
  omega

end
end FranklWangUniform.Local

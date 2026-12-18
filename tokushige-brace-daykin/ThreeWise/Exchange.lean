module

public import ThreeWise.Reduction

@[expose] public section

open Finset
namespace ThreeWise
variable {n a b c : ℕ} {V X Y : Finset (Fin n)}

theorem disjoint_choice (h : X ⊆ V) (le : X.card+b ≤ V.card) :
    ∃ Y ∈ V.powersetCard b, Disjoint X Y := by
  obtain ⟨Y,hy,e⟩ := exists_subset_card_eq (show b ≤ (V \ X).card by
    rw [card_sdiff_of_subset h]; omega)
  obtain ⟨hy,hd⟩ := subset_sdiff.mp hy
  exact ⟨Y,mem_powersetCard.mpr ⟨hy,e⟩,hd.symm⟩

private theorem adjacent_chain (P : Finset (Fin n) → Prop)
    (adj : ∀ X ∈ V.powersetCard a, ∀ Y ∈ V.powersetCard a,
      (X ∪ Y).card ≤ a+1 → (P X ↔ P Y))
    (hx : X ∈ V.powersetCard a) (hy : Y ∈ V.powersetCard a) : P X ↔ P Y := by
  suffices ∀ m : ℕ, ∀ A ∈ V.powersetCard a, (A \ Y).card < m → (P A ↔ P Y) from
    this _ X hx (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro A ha hm
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
    obtain ⟨ht,hf⟩ := mem_powersetCard.mp hy
    by_cases heq : A ⊆ Y
    · rw [eq_of_subset_of_card_le heq (by omega)]
    obtain ⟨i,hi,hiy⟩ := Finset.not_subset.mp heq
    obtain ⟨j,hj,hja⟩ := Finset.not_subset.mp
      (show ¬Y ⊆ A from fun h => heq (eq_of_subset_of_card_le h (by omega)).symm.subset)
    let B := insert j (A.erase i)
    have hB : B ∈ V.powersetCard a := by
      apply mem_powersetCard.mpr
      refine ⟨insert_subset (ht hj) ((erase_subset i A).trans hs),?_⟩
      unfold B
      rw [card_insert_of_notMem (by simp [hja]),card_erase_of_mem hi]
      have := card_pos.mpr ⟨_,hi⟩
      omega
    have h1 : A ∪ B ⊆ insert j A := union_subset (subset_insert _ _)
      (insert_subset_insert _ (erase_subset _ _))
    have h2 : B \ Y = (A \ Y).erase i := by
      ext x
      simp only [B,mem_insert,mem_sdiff,mem_erase]
      grind
    refine (adj A ha B hB ((card_le_card h1).trans (by
      rw [card_insert_of_notMem hja,he]))).trans (ih B hB ?_)
    have h3 := card_lt_card (erase_ssubset (mem_sdiff.mpr ⟨hi,hiy⟩))
    rw [h2]
    omega

private theorem same (P Q : Finset (Fin n) → Prop)
    (agree : ∀ X ∈ V.powersetCard a, ∀ Y ∈ V.powersetCard b, Disjoint X Y → (P X ↔ Q Y))
    (h : a+b+1 ≤ V.card) (hx : X ∈ V.powersetCard a) (hy : Y ∈ V.powersetCard a) :
    P X ↔ P Y := by
  refine adjacent_chain P ?_ hx hy
  intro A ha B hb hle
  obtain ⟨Z,hz,hd⟩ := disjoint_choice (union_subset (mem_powersetCard.mp ha).1
    (mem_powersetCard.mp hb).1) (show (A ∪ B).card+b ≤ V.card by omega)
  obtain ⟨ha',hb'⟩ := disjoint_union_left.mp hd
  exact (agree _ ha _ hz ha').trans (agree _ hb _ hz hb').symm

theorem consensus (P Q R : Finset (Fin n) → Prop) (h : a+b+c ≤ V.card)
    (agree : ∀ X ∈ V.powersetCard a, ∀ Y ∈ V.powersetCard b, ∀ Z ∈ V.powersetCard c,
      Disjoint X Y → Disjoint (X ∪ Y) Z → (P X ↔ Q Y) ∧ (P X ↔ R Z)) :
    ∃ t : Prop, (∀ X ∈ V.powersetCard a, P X ↔ t) ∧
      (∀ Y ∈ V.powersetCard b, Q Y ↔ t) ∧ (∀ Z ∈ V.powersetCard c, R Z ↔ t) := by
  have pq (A) (ha : A ∈ V.powersetCard a) (B) (hb : B ∈ V.powersetCard b) (hd : Disjoint A B) :
      P A ↔ Q B := by
    obtain ⟨sa,ea⟩ := mem_powersetCard.mp ha
    obtain ⟨sb,eb⟩ := mem_powersetCard.mp hb
    obtain ⟨C,hc,d⟩ := disjoint_choice (union_subset sa sb)
      (show (A ∪ B).card+c ≤ V.card by rw [card_union_of_disjoint hd]; omega)
    exact (agree A ha B hb C hc hd d).1
  have pr (A) (ha : A ∈ V.powersetCard a) (C) (hc : C ∈ V.powersetCard c) (hd : Disjoint A C) :
      P A ↔ R C := by
    obtain ⟨sa,ea⟩ := mem_powersetCard.mp ha
    obtain ⟨sc,ec⟩ := mem_powersetCard.mp hc
    obtain ⟨B,hb,d⟩ := disjoint_choice (union_subset sa sc)
      (show (A ∪ C).card+b ≤ V.card by rw [card_union_of_disjoint hd]; omega)
    obtain ⟨d1,d2⟩ := disjoint_union_left.mp d
    exact (agree A ha B hb C hc d1 (disjoint_union_left.mpr ⟨hd,d2.symm⟩)).2
  obtain ⟨A,ha⟩ := powersetCard_nonempty.mpr (show a ≤ V.card by omega)
  have hp (X) (hx : X ∈ V.powersetCard a) : P X ↔ P A := by
    by_cases hz : c = 0
    · subst c
      exact (pr X hx ∅ (by simp) (by simp)).trans (pr A ha ∅ (by simp) (by simp)).symm
    exact same P Q pq (by omega) hx ha
  refine ⟨P A,hp,?_,?_⟩
  · intro Y hy
    obtain ⟨s,e⟩ := mem_powersetCard.mp hy
    obtain ⟨X,hx,d⟩ := disjoint_choice s (show Y.card+a ≤ V.card by omega)
    exact (pq _ hx _ hy d.symm).symm.trans (hp _ hx)
  · intro Z hz
    obtain ⟨s,e⟩ := mem_powersetCard.mp hz
    obtain ⟨X,hx,d⟩ := disjoint_choice s (show Z.card+a ≤ V.card by omega)
    exact (pr _ hx _ hz d.symm).symm.trans (hp _ hx)

end ThreeWise

module

public import FranklWangUniform.DisjointDensity
public import FranklWangUniform.Active

@[expose] public section

namespace FranklWangUniform
open Finset

theorem tie_counts {p : EndpointParameters} (he : p.P = 0) {m : ℕ}
    (hm : m = p.n-5) :
    3*m.choose (p.d-2) + m.choose (p.d-3) = 2*m.choose (p.d-1) := by
  have hl := TailData.tie_large he
  have hd := p.l_lt_d
  have hn : p.n = p.d+p.l+p.d+1 := rfl
  have hq : p.q = p.d+p.l := rfl
  have a := Nat.choose_succ_right_eq m (p.d-2)
  have b := Nat.choose_succ_right_eq m (p.d-3)
  rw [show p.d-2+1 = p.d-1 by omega,show m-(p.d-2) = p.q-2 by omega] at a
  rw [show p.d-3+1 = p.d-2 by omega,show m-(p.d-3) = p.q-1 by omega] at b
  have e : 3*(p.d-1)*(p.q-1) + (p.d-1)*(p.d-2) = 2*(p.q-2)*(p.q-1) := by
    zify [show 1 ≤ p.d by omega,show 2 ≤ p.d by omega,show 1 ≤ p.q by omega,
      show 2 ≤ p.q by omega]
    rw [hq]
    push_cast
    unfold EndpointParameters.P at he
    linarith
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p.q-2 by omega)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p.q-1 by omega)
  calc
    _ = 3 * (m.choose (p.d-2) * (p.q-2)) * (p.q-1) +
        (m.choose (p.d-3) * (p.q-1)) * (p.q-2) := by ring
    _ = m.choose (p.d-1) * (3*(p.d-1)*(p.q-1) + (p.d-1)*(p.d-2)) := by
      rw [← a,← b,mul_right_comm (m.choose (p.d-2)) (p.d-2),← a]
      ring
    _ = _ := by rw [e]; ring

namespace TailData
variable {p : EndpointParameters} (T : TailData p) {W : Finset (Fin p.n)}

theorem single_outside (all : ∀ x ∈ T.single, T.Core (T.tail \ x) W) :
    T.single ⊆ (T.tail \ W).powersetCard (p.d-1) := by
  intro x hx
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp (mem_filter.mp hx).1
  exact mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr
    ⟨sx hi,fun h => (mem_sdiff.mp ((all x hx).2.1.1 h)).2 hi⟩,cx⟩

theorem pattern_bound (all : ∀ x ∈ T.single, T.Core (T.tail \ x) W)
    {i : ℕ} (hi : 2 ≤ i) (hd : i ≤ p.d) :
    W.card.choose i * (away (T.tail \ W) T.single (p.d-i)).card ≤
      ((T.forbidden p.d).filter fun A => (A ∩ W).card = i).card := by
  let P := W.powersetCard i ×ˢ away (T.tail \ W) T.single (p.d-i)
  let f (a : Finset (Fin p.n) × Finset (Fin p.n)) := a.1 ∪ a.2
  have info (a) (ha : a ∈ P) :
      f a ∈ T.forbidden p.d ∧ f a ∩ W = a.1 ∧ f a \ W = a.2 := by
    rcases a with ⟨E,Y⟩
    obtain ⟨he,hy⟩ := mem_product.mp ha
    obtain ⟨se,ce⟩ := mem_powersetCard.mp he
    obtain ⟨hy,x,hx,hdx⟩ := mem_filter.mp hy
    obtain ⟨sy,cy⟩ := mem_powersetCard.mp hy
    obtain ⟨_,hw,rule⟩ := all x hx
    have s : E ∪ Y ⊆ T.tail \ x := union_subset (se.trans hw.1)
      (fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp (sy h)).1,fun e => disjoint_left.mp hdx e h⟩)
    have d : Disjoint E Y := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (sy h')).2 (se h)
    have c : (E ∪ Y).card = p.d := by rw [card_union_of_disjoint d,ce,cy]; omega
    have e : (E ∪ Y) ∩ W = E := by
      ext z
      have hn : z ∈ Y → z ∉ W := fun h => (mem_sdiff.mp (sy h)).2
      simp only [mem_inter,mem_union]
      grind
    refine ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨s.trans sdiff_subset,c⟩,?_⟩,e,?_⟩
    · rw [show f (E,Y) = E ∪ Y from rfl,rule _ (mem_powersetCard.mpr ⟨s,c⟩),e,ce]
      omega
    ext z
    have hn : z ∈ Y → z ∉ W := fun h => (mem_sdiff.mp (sy h)).2
    simp only [f,mem_union,mem_sdiff]
    grind
  have eq : P.card = W.card.choose i * (away (T.tail \ W) T.single (p.d-i)).card :=
    by unfold P; rw [card_product,card_powersetCard]
  rw [← eq]
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨h,e,_⟩ := info a ha
    exact mem_filter.mpr ⟨h,by rw [e]; exact (mem_powersetCard.mp (mem_product.mp ha).1).2⟩
  intro a ha b hb h
  obtain ⟨_,u,v⟩ := info a ha
  obtain ⟨_,r,s⟩ := info b hb
  rw [h,r] at u
  rw [h,s] at v
  exact Prod.ext u.symm v.symm

theorem fullness (he : T.H.card = (p.n-2).choose p.d) (hne : T.single.Nonempty)
    (ht : p.P = 0) (cw : W.card = 3) (sw : W ⊆ T.tail)
    (all : ∀ x ∈ T.single, T.Core (T.tail \ x) W) :
    T.single = (T.tail \ W).powersetCard (p.d-1) := by
  have hl := tie_large ht
  have hd := p.l_lt_d
  have hn : p.n = p.d+p.l+p.d+1 := rfl
  have hm : (T.tail \ W).card = p.n-5 := by
    rw [card_sdiff_of_subset sw,T.tail_card,cw]; omega
  have hz := (tightness_of_shifted_maximum T missingSetCount localScoreBound doubleSectionSurplus he).1
  have hu := sectionBudget T
  rw [he,hz,card_empty,Nat.cast_zero,add_zero,add_le_add_iff_left] at hu
  have hu' : (T.forbidden p.d).card ≤ 2*T.single.card := by exact_mod_cast hu
  have h₂ := T.pattern_bound all (le_refl 2) (by omega)
  have h₃ := T.pattern_bound all (by decide : 2 ≤ 3) (by omega)
  rw [cw,show Nat.choose 3 2 = 3 by decide] at h₂
  rw [cw,Nat.choose_self,one_mul] at h₃
  have sub : ((T.forbidden p.d).filter fun A => (A ∩ W).card = 2) ∪
      ((T.forbidden p.d).filter fun A => (A ∩ W).card = 3) ⊆ T.forbidden p.d :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have u := (card_le_card sub).trans hu'
  rw [card_union_of_disjoint (disjoint_left.mpr (by
    intro A h h'; have := (mem_filter.mp h).2; have := (mem_filter.mp h').2; omega))] at u
  have h := (Nat.add_le_add h₂ h₃).trans u
  obtain ⟨_,eq⟩ := away_density (T.single_outside all) hne
    (by omega : p.d-1+(p.d-2) < (T.tail \ W).card)
  have a := (away_density (T.single_outside all) hne
    (by omega : p.d-1+(p.d-3) < (T.tail \ W).card)).1
  apply eq
  have b := congrArg (fun c => T.single.card * c) (tie_counts ht hm)
  linarith only [a,b,Nat.mul_le_mul_right ((T.tail \ W).card.choose (p.d-1)) h]

end TailData
end FranklWangUniform

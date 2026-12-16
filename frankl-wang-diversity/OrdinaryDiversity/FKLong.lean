module

public import OrdinaryDiversity.Sections

@[expose] public section

open Finset
namespace FranklWang

theorem long_bound {n t : ℕ} {F : Family n} {a b : Fin n} {U V : Finset (Fin n)}
    (hu : uniform F t) (_hk : 4 ≤ t) (_hn : 2*t < n) (hab : a ≠ b)
    (ha : a ∉ U) (hb : b ∉ U) (ha' : a ∉ V) (hb' : b ∉ V)
    (hd : Disjoint U V) (he : #U = #V) (h : 2 ≤ #U) :
    #((exclusive F a b).filter (fun X => Disjoint U X ∧ V ⊆ X)) ≤ (n-6).choose (t-3) := by
  obtain ⟨c,hc,d,hd',hcd⟩ := one_lt_card.mp h
  obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp (show 1 < #V by omega)
  let P : Finset (Fin n) := {a,v,w}
  let Q : Finset (Fin n) := {b,c,d}
  have hP : #P = 3 := card_eq_three.mpr ⟨a,v,w,by grind,by grind,hvw,rfl⟩
  have hQ : #Q = 3 := card_eq_three.mpr ⟨b,c,d,by grind,by grind,hcd,rfl⟩
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro i hi hj
    have g : i ∈ U → i ∉ V := fun h => disjoint_left.mp hd h
    simp [P,Q] at hi hj
    grind
  have card : #((P ∪ Q)ᶜ) = n-6 := by
    rw [card_compl,card_union_of_disjoint dis,hP,hQ,Fintype.card_fin]
  have sub {X : Finset (Fin n)} (hx : X ∈ (exclusive F a b).filter (fun X => Disjoint U X ∧ V ⊆ X)) :
      P ⊆ X := by
    simp only [mem_filter,exclusive] at hx
    exact insert_subset hx.1.2.1 (insert_subset (hx.2.2 hv) (singleton_subset_iff.mpr (hx.2.2 hw)))
  rw [← card,← card_powersetCard]
  apply card_le_card_of_injOn (fun X => X \ P)
  · intro X hx
    have hp := sub hx
    obtain ⟨m,hd,hv⟩ := mem_filter.mp hx
    obtain ⟨hm,_,hnb⟩ := mem_filter.mp m
    apply mem_powersetCard.mpr
    refine ⟨?_,by rw [card_sdiff_of_subset hp,hu X hm,hP]⟩
    intro i hi
    obtain ⟨hX,hn⟩ := mem_sdiff.mp hi
    apply mem_compl.mpr
    intro hj
    have hq := (mem_union.mp hj).resolve_left hn
    have g : i ∈ U → i ∉ X := fun h => disjoint_left.mp hd h
    simp [Q] at hq
    grind
  intro X hx Y hy e
  have he := sub hx
  have hg := sub hy
  change X \ P = Y \ P at e
  ext i
  have g := Finset.ext_iff.mp e i
  simp at g
  grind

end FranklWang

module
public import FractionalLooms.Closure
public import FractionalLooms.Integral
public import FractionalLooms.Fractional
public import FractionalLooms.Multiply

public section
namespace Loom
open Finset

theorem baseLoom : IsLoom A B 8 := by
  have sizeB : ∀ e ∈ B, e.card = 8 := by
    rintro e ⟨_,_,h⟩
    exact h
  have sizeA : ∀ e ∈ A, e.card = 8 := by
    rintro _ ⟨s,_,hc,rfl⟩
    exact (card_fill s).trans hc
  refine ⟨by decide,⟨supportA,?_,?_⟩,⟨supportB,b_bound,?_⟩,cross⟩
  · intro s hs
    by_contra h
    exact h (sizeB s (aSmall s hs (by omega))).ge
  · intro s
    refine ⟨fun hb => ⟨?_,sizeB _ hb⟩,fun h => aSmall _ h.1 h.2.le⟩
    intro e he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ s).card by rw [cross _ he _ hb]; decide)
    exact ⟨x,mem_inter.mp hx⟩
  · intro s
    refine ⟨fun ha => ⟨?_,sizeA _ ha⟩,fun h => b_closed _ h.1 h.2⟩
    intro e he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (s ∩ e).card by rw [cross _ ha _ he]; decide)
    exact ⟨x,(mem_inter.mp hx).symm⟩

theorem base : Result A B 8 15 (15 / 2) := by
  let x : Cell := ⟨0,⟨0,by decide⟩⟩
  obtain ⟨e,he,_⟩ := supportA x
  obtain ⟨b,hb,_⟩ := supportB x
  exact complete_result baseLoom ⟨e,he⟩ ⟨b,hb⟩
    (fun s hs => jointLower s (hits_union.mp hs).1 (hits_union.mp hs).2) common lowerA lowerB

theorem order : Fintype.card Cell = 65 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide +kernel
end Loom

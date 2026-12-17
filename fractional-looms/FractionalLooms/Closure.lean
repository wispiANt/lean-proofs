module
public import FractionalLooms.Tiles

@[expose] public section
namespace Loom
open Finset

theorem one_tile {s : Finset T} (hs : Spans s) (hc : (∑ i ∈ s, size i) = 8) (p : P) :
    (s ∩ star p).card = 1 := by
  have hl := link_count hs hc
  obtain ⟨h₁,h₂⟩ := counts s
  have he : (∑ q : P, (s ∩ star q).card) = ∑ q : P, 1 := by
    calc
      _ = ∑ q : P, ∑ i ∈ s, if q ∈ pts i then 1 else 0 := by
        apply sum_congr rfl
        intro q _
        rw [← sum_filter, show s ∩ star q = s.filter (fun i => q ∈ pts i) by
          ext; simp [star]]
        simp
      _ = ∑ i ∈ s, (pts i).card := by
        rw [sum_comm]
        simp
      _ = _ := by simp [P]; omega
  symm
  apply (sum_eq_sum_iff_of_le _).mp he.symm p (mem_univ _)
  intro q _
  obtain ⟨i,hi,hq⟩ := hs q
  exact card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hq⟩⟩⟩

theorem cross : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = 1 := by
  rintro _ ⟨s,hs,hc,rfl⟩ b ⟨p,hb,h8⟩
  have inj : Set.InjOn Sigma.fst (↑b : Set Cell) :=
    card_image_iff.mp (by rw [hb,card_star,h8])
  have him : (fill s ∩ b).image Sigma.fst = s ∩ star p := by
    rw [← hb]
    ext i
    simp only [mem_inter,mem_image,mem_fill]
    constructor
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨hx,x,hy,rfl⟩
    · rintro ⟨hx,x,hy,rfl⟩
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  rw [← card_image_of_injOn (f := Sigma.fst) (s := fill s ∩ b)
    (inj.mono (by intro x hx; exact (mem_inter.mp hx).2)), him,one_tile hs hc]

theorem b_bound (s : Finset Cell) (h : Hits B s) : 8 ≤ s.card := by
  have sub : fill (full s) ⊆ s := fun x hx =>
    (mem_filter.mp (mem_fill.mp hx)).2 (mem_block.mpr rfl)
  exact (span_bound (spans_full h)).trans (by rw [← card_fill]; exact card_le_card sub)

theorem b_closed (s : Finset Cell) (h : Hits B s) (hc : s.card = 8) : s ∈ A := by
  have sub : fill (full s) ⊆ s := fun x hx =>
    (mem_filter.mp (mem_fill.mp hx)).2 (mem_block.mpr rfl)
  have he := span_bound (spans_full h)
  have hc' := card_le_card sub
  rw [card_fill] at hc'
  exact ⟨full s,spans_full h,by omega,(eq_of_subset_of_card_le sub (by rw [card_fill]; omega)).symm⟩
end Loom

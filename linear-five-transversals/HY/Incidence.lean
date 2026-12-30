module
public import HY.IncidenceLocal

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical

variable {α : Type*} [DecidableEq α] {V T e : Finset α} {E : Finset (Finset α)}

theorem color_selected (S : State V E T) :
    (∑ x ∈ e ∩ T, color E T x e) =
    (mult T e - (red E T e : ℤ)) * edgesPrice (mult T e) (red E T e) (feeders E T e).card 1 +
    red E T e * edgesPrice (mult T e) (red E T e) (feeders E T e).card 2 := by
  let L := e ∩ lamps E T
  have sub : L ⊆ e ∩ T := inter_subset_inter (Subset.refl _) lamps_sub
  have lit : ∀ x ∈ L, color E T x e =
      edgesPrice (mult T e) (red E T e) (feeders E T e).card 2 := by
    intro x hx
    obtain ⟨_,xl⟩ := mem_inter.mp hx
    have xt := lamps_sub xl
    simp only [color,xt,↓reduceIte,(S.lit xt).mpr xl]
  have dark : ∀ x ∈ (e ∩ T) \ L, color E T x e =
      edgesPrice (mult T e) (red E T e) (feeders E T e).card 1 := by
    intro x hx
    obtain ⟨mem,no⟩ := mem_sdiff.mp hx
    obtain ⟨xe,xt⟩ := mem_inter.mp mem
    have ne : light (profile E T x) ≠ 1 := fun eq =>
      no (mem_inter.mpr ⟨xe,(S.lit xt).mp eq⟩)
    have zero : light (profile E T x) = 0 := by unfold light at *; split <;> grind
    simp only [color,xt,↓reduceIte,zero,add_zero]
  rw [←sum_inter_add_sum_sdiff (e ∩ T) L,inter_eq_right.mpr sub,
    sum_congr rfl lit,sum_congr rfl dark,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_sdiff_of_subset sub,Int.natCast_sub (card_le_card sub),add_comm]
  rfl

theorem color_external (S : State V E T) (he : e ∈ E) :
    (∑ x ∈ e \ T, color E T x e) =
    (5 - (mult T e : ℤ)) * edgesPrice (mult T e) (red E T e) (feeders E T e).card 0 +
    (feeders E T e).card * sumPrice (mult T e) (red E T e) (feeders E T e).card := by
  have out : ∀ x ∈ e \ T, color E T x e =
      edgesPrice (mult T e) (red E T e) (feeders E T e).card 0 +
      ((↑((incoming E T x).card - lightBit E T e) : ℤ)) *
        sumPrice (mult T e) (red E T e) (feeders E T e).card := by
    intro x hx
    obtain ⟨xe,xt⟩ := mem_sdiff.mp hx
    rw [←owner_eq S.opt he,Int.natCast_sub (owner_le_incoming S he xe xt)]
    simp [color,xt]
  rw [sum_congr rfl out,sum_add_distrib,sum_const,nsmul_eq_mul,outside_card S he,
    Int.natCast_sub (label_iff.mp (mult_label S.five S.opt he)).2,←sum_mul]
  have num : (↑(feeders E T e).card : ℤ) =
      ∑ x ∈ e \ T, (↑((incoming E T x).card - lightBit E T e) : ℤ) := by
    rw [feeders_card S.lin he,Nat.cast_sum]
  rw [num]
  rfl

theorem color_lt (S : State V E T) (he : e ∈ E) :
    (∑ x ∈ e, color E T x e) + 22*criticalPrice < 735*scale := by
  have pay := edge_check _ (mult_label S.five S.opt he) _
    (List.mem_range.mpr (Nat.lt_succ_of_le (red_le (E := E) (T := T) (e := e))))
    _ (feeders_range S he)
  rw [← sum_inter_add_sum_sdiff e T,color_selected S,color_external S he]
  unfold edgeCost at pay
  omega

end HenningYeo.Prices

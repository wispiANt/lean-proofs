module

public import Joined.Tree.PositionCoupling

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- For position sets of equal size, one can replace the selected set
using a permutation that fixes every position outside their symmetric
difference. This applies in particular to moving only the newly added
or removed positions of a private continuation. -/
theorem position_set_shuffle {m : ℕ} (A B : Row m) (hAB : A.card = B.card) :
    ∃ π : Equiv.Perm (Fin m), π • A = B ∧
      ∀ x, (x ∈ A ↔ x ∈ B) → π x = x := by
  classical
  generalize he : (A \ B).card = d
  induction d using Nat.strong_induction_on generalizing A with
  | ind d ih =>
    by_cases h : d = 0
    · have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (he.trans h))
      have hEq := eq_of_subset_of_card_le hsub hAB.ge
      exact ⟨1, by simp [hEq], by simp⟩
    · have hd : 0 < d := Nat.pos_of_ne_zero h
      obtain ⟨x,hx⟩ : (A \ B).Nonempty := card_pos.mp (he ▸ hd)
      obtain ⟨y,hy⟩ : (B \ A).Nonempty := card_pos.mp (card_sdiff_comm hAB ▸ (he ▸ hd))
      obtain ⟨hxA,hxB⟩ := mem_sdiff.mp hx
      obtain ⟨hyB,hyA⟩ := mem_sdiff.mp hy
      have hxy : x ≠ y := fun h => hxB (by simpa only [h] using hyB)
      let T := insert y (A.erase x)
      have hw : (Equiv.swap x y : Equiv.Perm (Fin m)) • A = T := by
        ext z
        rw [← image_smul]
        change z ∈ A.image (Equiv.swap x y) ↔ z ∈ T
        simp only [mem_image, T, mem_insert, mem_erase]
        constructor
        · rintro ⟨u,hu,rfl⟩
          by_cases hux : u = x
          · exact Or.inl (by simp [hux])
          · have huy : u ≠ y := fun he => hyA (by simpa only [he] using hu)
            rw [Equiv.swap_apply_of_ne_of_ne hux huy]
            exact Or.inr ⟨hux,hu⟩
        · rintro (rfl | ⟨hzx,hz⟩)
          · exact ⟨x,hxA,Equiv.swap_apply_left _ _⟩
          · have hzy : z ≠ y := fun he => hyA (by simpa only [he] using hz)
            exact ⟨z,hz,Equiv.swap_apply_of_ne_of_ne hzx hzy⟩
      have hTc : T.card = B.card := by
        rw [← hw,Finset.card_smul_finset,hAB]
      have hdT : (T \ B).card = d-1 := by
        have hT : T \ B = (A \ B).erase x := by
          ext z
          simp only [T,mem_sdiff,mem_insert,mem_erase]
          constructor
          · rintro ⟨hz,hzB⟩
            obtain ⟨hn,hzA⟩ := hz.resolve_left (fun e => hzB (e ▸ hyB))
            exact ⟨hn,hzA,hzB⟩
          · rintro ⟨hn,hzA,hzB⟩
            exact ⟨Or.inr ⟨hn,hzA⟩,hzB⟩
        rw [hT,card_erase_of_mem hx,he]
      obtain ⟨ρ,hρ,hρfix⟩ := ih (d-1) (by omega) T hTc hdT
      refine ⟨ρ*(Equiv.swap x y),by rw [mul_smul,hw,hρ],?_⟩
      intro z hz
      have hzx : z ≠ x := by rintro rfl; exact hxB (hz.mp hxA)
      have hzy : z ≠ y := by rintro rfl; exact hyA (hz.mpr hyB)
      rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hzx hzy]
      apply hρfix z
      simp only [T,mem_insert,mem_erase]
      exact ⟨fun h => hz.mp (h.resolve_left hzy).2, fun h => Or.inr ⟨hzx,hz.mpr h⟩⟩

end WindowTree

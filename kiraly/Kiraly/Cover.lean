module
public import Kiraly.Stars

public section
namespace Kiraly
open Finset
variable {n : ℕ} {f : L n → R n → C n}

/-- A split at v guarantees a suitable h for every exceptional row.
If no color splits, any third coordinate works. -/
theorem pivot (hf : Agrees f) :
    ∃ v, ∀ i, ∃ h, h ≠ v ∧ h ≠ i ∧ star f h i = star f h v := by
  by_cases split : ∃ v a b, v ≠ a ∧ v ≠ b ∧ star f v a ≠ star f v b
  · obtain ⟨v,a,b,va,vb,d⟩ := split
    refine ⟨v, fun i => ?_⟩
    by_cases vi : v = i
    · subst i
      exact ⟨a,va.symm,va.symm,rfl⟩
    have step (h : C n) (vh : v ≠ h) (diff : star f v h ≠ star f v i) :
        h ≠ v ∧ h ≠ i ∧ star f h i = star f h v := by
      have hi : h ≠ i := fun e => diff (congrArg (star f v) e)
      exact ⟨vh.symm,hi,((triple hf vh vi hi).resolve_left diff).symm⟩
    by_cases e : star f v a = star f v i
    · exact ⟨b, step b vb (fun g => d (e.trans g.symm))⟩
    exact ⟨a, step a va e⟩
  refine ⟨none, fun i => ?_⟩
  have ex : ∃ h : C n, h ≠ none ∧ h ≠ i := by
    by_cases e : i = one
    · exact ⟨two, by simp [two], by simp [e,one,two]⟩
    exact ⟨one, by simp [one], Ne.symm e⟩
  obtain ⟨h,hv,hi⟩ := ex
  exact ⟨h,hv,hi,Classical.byContradiction fun d => split ⟨h,i,none,hi,hv,d⟩⟩

theorem upper (hf : Agrees f) :
    ∃ T, Covers f T ∧ T.card ≤ 2*n + 2 := by
  classical
  obtain ⟨v,hv⟩ := pivot hf
  let s : C n → Component f := fun h => ⟨h,star f h v⟩
  let c : Fin n → Component f := fun a =>
    ⟨v,(mono f v).connectedComponentMk (.inl (.inl a))⟩
  let U := univ.erase v
  let T := U.image s ∪ univ.image c
  have mem (h) (ne : h ≠ v) : s h ∈ T :=
    mem_union_left _ (mem_image.mpr ⟨h,mem_erase.mpr ⟨ne,mem_univ _⟩,rfl⟩)
  refine ⟨T,?_,?_⟩
  · rintro ((a | ⟨i,z⟩) | ⟨p,w⟩)
    · exact ⟨c a,mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩),rfl⟩
    · obtain ⟨h,ne,hi,e⟩ := hv i
      exact ⟨s h,mem h ne,(inStar hf hi z).trans e⟩
    · obtain ⟨z,hz⟩ : ∃ z : Z n, z ≠ w := by
        by_cases e : w = 0
        · exact ⟨1,by simp [e]⟩
        exact ⟨0,Ne.symm e⟩
      let h := f (.inr (v,z)) (p,w)
      have ne : h ≠ v := (choices hf v z p w (.inr hz)).1
      have e : lc f h v z = rc f h (p,w) := edgeEq rfl
      exact ⟨s h,mem h ne,e.symm.trans (inStar hf ne z)⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simp [U,card_erase_of_mem,C,B]
    omega

end Kiraly

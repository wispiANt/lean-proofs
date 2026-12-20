module
public import Multipartite.Lift
@[expose] public section
namespace Gap.Inner
open Finset
open scoped Classical
variable {X B F : Type} [Fintype F] [Nonempty F]

/-- A greedy matching, choosing the last point first in the induction. -/
theorem greedy (W : Finset X) (bad : X → Finset F)
    (h : ∀ J ⊆ W, J.Nonempty → ∃ x ∈ J, (bad x).card + J.card ≤ Fintype.card F) :
    ∃ f : X → F, Set.InjOn f ↑W ∧ ∀ x ∈ W, f x ∉ bad x := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with hw | hw
    · subst W
      exact ⟨fun _ => Classical.arbitrary F, by simp, by simp⟩
    obtain ⟨x,hx,hh⟩ := h W (Subset.refl _) hw
    obtain ⟨f, hf, hg⟩ := ih _ (erase_ssubset hx)
      (fun J hj => h J (hj.trans (erase_subset _ _)))
    have hc : (bad x ∪ (W.erase x).image f).card < (univ : Finset F).card := by
      have hm := card_union_le (bad x) ((W.erase x).image f)
      have hn := card_image_le (s := W.erase x) (f := f)
      have ho := card_erase_lt_of_mem hx
      rw [card_univ]
      omega
    obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card hc
    simp only [mem_union, not_or] at hy
    refine ⟨Function.update f x y, ?_, ?_⟩
    · intro a ha b hb e
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · simp [hax, hbx] at e
        exact (hy.2 (mem_image.mpr ⟨b, mem_erase.mpr ⟨hbx,hb⟩, e.symm⟩)).elim
      · simp [hax,hbx] at e
        exact (hy.2 (mem_image.mpr ⟨a, mem_erase.mpr ⟨hax,ha⟩, e⟩)).elim
      · simp [hax,hbx] at e
        exact hf (mem_erase.mpr ⟨hax,ha⟩) (mem_erase.mpr ⟨hbx,hb⟩) e
    · intro a ha
      by_cases hax : a = x
      · subst a
        simpa using hy.1
      · simpa [hax] using hg a (mem_erase.mpr ⟨hax,ha⟩)

def Separate (b : X → B) (W : Finset X) (f : X → F) :=
  ∀ x ∈ W, ∀ y ∈ W, b x = b y → f x = f y → x = y

theorem assign (b : X → B) (W : Finset X) (bad : X → Finset F)
    (h : ∀ i, ∀ J ⊆ W.filter (fun x => b x = i), J.Nonempty →
      ∃ x ∈ J, (bad x).card + J.card ≤ Fintype.card F) :
    ∃ f : X → F, Separate b W f ∧ ∀ x ∈ W, f x ∉ bad x := by
  choose f hf hg using fun i => greedy _ bad (h i)
  refine ⟨fun x => f (b x) x, ?_, fun x hx => hg _ _ (mem_filter.mpr ⟨hx,rfl⟩)⟩
  intro x hx y hy e ee
  dsimp at ee
  rw [e] at ee
  exact hf _ (mem_filter.mpr ⟨hx,e⟩) (mem_filter.mpr ⟨hy,rfl⟩) ee
end Gap.Inner

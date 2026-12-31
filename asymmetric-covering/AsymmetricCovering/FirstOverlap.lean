module
public import AsymmetricCovering.FirstLaw

/-! Along a line, count uses of each mark after deleting fixed tests.
Using ordered pairs rather than unordered pairs costs a constant factor. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K]
variable (F : Frame I A K) (z : Space I K) (w : K) (a : A)

def remaining (x : K) := allTests F (z + ray F a x) w \ fixedTests F z w a

omit [DecidableEq A] in
theorem witness (x : K) (y : Space I K) (hy : y ∈ remaining F z w a x) :
    ∃ i : A ⊕ A × A, ∀ u : K,
      (match i with
       | .inl g => foot F g (z + ray F a u)
       | .inr p => mark F p.1 p.2 (z + ray F a u) w) = y ↔ u = x := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hy
  rw [← fixed_along F a x] at hn
  rcases mem_union.mp hm with h|h
  · obtain ⟨g,_,rfl⟩ := mem_image.mp h
    have hga : g ≠ a := by
      rintro rfl
      exact hn (mem_insert_self _ _)
    refine ⟨.inl g,fun u => ⟨fun he => ?_,by rintro rfl; rfl⟩⟩
    apply height_inj F hga z
    simpa using congrArg second he
  · obtain ⟨⟨g,l⟩,hgl,rfl⟩ := mem_image.mp h
    have hne : F.row g ≠ F.row l := (mem_filter.mp hgl).2
    have hag : a ≠ g := by
      rintro rfl
      exact hn (mem_insert_of_mem (mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hne⟩,rfl⟩))
    have hal : a ≠ l := by
      rintro rfl
      exact hn (mem_insert_of_mem (mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hne.symm⟩,
        mark_symm F (fun he => hne.symm (congrArg F.row he)) _ _⟩))
    exact ⟨.inr (g,l),fun u => (mark_inj F hne hag hal z w).eq_iff⟩

omit [DecidableEq A] in
theorem uses (S : Finset K) (y : Space I K) :
    (S.filter (fun x => y ∈ remaining F z w a x)).card ≤
      Fintype.card A + Fintype.card A * Fintype.card A := by
  let C := S.filter (fun x => y ∈ remaining F z w a x)
  have h (x : C) := witness F z w a x.val y (mem_filter.mp x.property).2
  choose f hf using h
  have hi : Function.Injective f := by
    intro x u he
    apply Subtype.ext
    have hx := (hf x x.val).mpr rfl
    rw [he] at hx
    exact (hf u x.val).mp hx
  simpa [C,Fintype.card_sum,Fintype.card_prod] using Fintype.card_le_of_injective f hi

theorem line_overlap (S : Finset K) (hS : ∀ x ∈ S, regular F (z + ray F a x) w)
    (x : K) (hx : x ∈ S) :
    (S.filter (fun u => ¬ Disjoint (remaining F z w a x) (remaining F z w a u))).card ≤
      (Fintype.card A + pairs F) * (Fintype.card A + Fintype.card A * Fintype.card A) := by
  refine test_overlap S (remaining F z w a) _ _ ?_ (uses F z w a S) x hx
  intro u hu
  exact (card_le_card sdiff_subset).trans (all_card F (hS u hu)).le

end
end AsymmetricCovering.Geometry.First

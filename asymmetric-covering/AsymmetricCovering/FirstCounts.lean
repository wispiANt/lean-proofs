module
public import AsymmetricCovering.Directions

/-! Ye Lemmas 6 and 7. Count marks as distinct indices in the long space. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K]
variable (F : Frame I A K) {z : Space I K} {w : K}

def others (a : A) := univ.filter fun b => F.row a ≠ F.row b
def ordered := univ.filter fun p : A × A => F.row p.1 ≠ F.row p.2
def pairs := (ordered F).card / 2
def singles (z : Space I K) := univ.image fun a => foot F a z
def doubles (z : Space I K) (w : K) :=
  (ordered F).image fun p => mark F p.1 p.2 z w
def allTests (z : Space I K) (w : K) := singles F z ∪ doubles F z w
def fixedTests (z : Space I K) (w : K) (a : A) :=
  insert (foot F a z) ((others F a).image fun b => mark F a b z w)

omit [DecidableEq A] [DecidableEq K] [Fintype I] [Field K] in
theorem ordered_card {D : ℕ} (h : ∀ a, (others F a).card = D) :
    (ordered F).card = Fintype.card A * D := by
  have he : (ordered F).card = ∑ a, (others F a).card := by
    simp only [ordered,others,card_filter,Fintype.sum_prod_type]
  rw [he]
  simp [h]

omit [DecidableEq A] in
theorem singles_card (hz : first z ≠ 0) :
    (singles F z).card = Fintype.card A := by
  unfold singles
  rw [card_image_of_injective,card_univ]
  intro a b hab
  apply height_unique F hz
  simpa using congrArg second hab

theorem doubles_card (hr : regular F z w) :
    (doubles F z w).card = pairs F := by
  let f : A × A → Space I K := fun p => mark F p.1 p.2 z w
  let U := fun m => (ordered F).filter (fun a => f a = m)
  have hd : (↑(doubles F z w) : Set (Space I K)).PairwiseDisjoint U := by
    intro m _ l _ hml
    exact disjoint_left.mpr fun a ha hb =>
      hml ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hu : (doubles F z w).biUnion U = ordered F := by
    ext a
    constructor
    · intro ha
      obtain ⟨m,_,hm⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hm).1
    · intro ha
      exact mem_biUnion.mpr ⟨f a,mem_image_of_mem f ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  have ht (m) (hm : m ∈ doubles F z w) : (U m).card = 2 := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hm
    have h : F.row a ≠ F.row b := (mem_filter.mp hab).2
    have hn : a ≠ b := fun e => h (congrArg F.row e)
    have he : U (mark F a b z w) = {(a,b),(b,a)} := by
      ext ⟨c,d⟩
      rw [mem_insert,mem_singleton,mem_filter]
      constructor
      · rintro ⟨hcd,he⟩
        exact (mark_unique F (a := c) (b := d) (mem_filter.mp hcd).2 h hr he).imp
          (fun e => Prod.ext e.1 e.2) (fun e => Prod.ext e.1 e.2)
      · rintro (e|e)
        · cases e; exact ⟨hab,rfl⟩
        · cases e
          exact ⟨mem_filter.mpr ⟨mem_univ _,h.symm⟩,mark_symm F hn.symm z w⟩
    rw [he,card_pair (fun e => hn (congrArg Prod.fst e))]
  have h := card_biUnion hd
  rw [hu,sum_congr rfl ht,sum_const,smul_eq_mul] at h
  rw [pairs,h,Nat.mul_div_cancel _ (by decide : 0 < 2)]

omit [DecidableEq A] in
theorem doubles_disjoint (hr : regular F z w) :
    Disjoint (singles F z) (doubles F z w) := by
  apply disjoint_left.mpr
  intro m hm hn
  obtain ⟨a,_,rfl⟩ := mem_image.mp hm
  obtain ⟨⟨b,c⟩,h,he⟩ := mem_image.mp hn
  have hb : F.row b ≠ F.row c := (mem_filter.mp h).2
  exact mark_ne_foot F (fun e => hb (congrArg F.row e)) hr a he

theorem all_card (hr : regular F z w) :
    (allTests F z w).card = Fintype.card A + pairs F := by
  rw [allTests,card_union_of_disjoint (doubles_disjoint F hr),singles_card F hr.1,
    doubles_card F hr]

omit [DecidableEq A] in
theorem fixed_card (hr : regular F z w) (a : A) :
    (fixedTests F z w a).card = (others F a).card + 1 := by
  unfold fixedTests
  rw [card_insert_of_notMem]
  · congr 1
    apply card_image_of_injOn
    intro b hb c hc he
    rcases mark_unique F (a := a) (b := b) (g := a) (l := c) (mem_filter.mp hb).2
      (mem_filter.mp hc).2 hr he with h|h
    · exact h.2
    · exact h.2.trans h.1
  · intro hm
    obtain ⟨b,hb,he⟩ := mem_image.mp hm
    have h : F.row a ≠ F.row b := (mem_filter.mp hb).2
    exact mark_ne_foot F (fun e => h (congrArg F.row e)) hr a he

omit [DecidableEq A] in
theorem double_target {v : K} (hne : w ≠ v) :
    Disjoint (doubles F z w) (doubles F z v) := by
  have key (x : Space I K) (u : K) (h : x ∈ doubles F z u) : second x = u := by
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    have hab : F.row a ≠ F.row b := (mem_filter.mp hp).2
    exact mark_height F (fun e => hab (congrArg F.row e)) z u
  exact disjoint_left.mpr fun x h h' => hne ((key x w h).symm.trans (key x v h'))

omit [DecidableEq A] in
theorem fixed_subset (a : A) : fixedTests F z w a ⊆ allTests F z w := by
  intro m hm
  rcases mem_insert.mp hm with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,h.symm⟩)
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image.mpr
      ⟨(a,b),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩)

omit [DecidableEq A] in
theorem fixed_along (a : A) (x : K) :
    fixedTests F (z + ray F a x) w a = fixedTests F z w a := by
  unfold fixedTests
  rw [foot_translate]
  congr 1
  apply image_congr
  intro b hb
  have hab : F.row a ≠ F.row b := (mem_filter.mp hb).2
  exact mark_along F (fun h => hab (congrArg F.row h)) z w x

omit [DecidableEq A] [DecidableEq K] [Fintype I] in
theorem others_tower {L : Type} [Field L] [Field I] [Fintype Lˣ] [Fintype I]
    (T : Tower L I K) (a : Tower.Dir L I) :
    (others T.frame a).card = Fintype.card (Tower.Dir L I) - Fintype.card Lˣ := by
  have he : (univ.filter fun b : Tower.Dir L I => T.frame.row a = T.frame.row b) =
      univ.image (fun u : Lˣ => (a.1,u)) := by
    ext ⟨b,u⟩
    rw [mem_filter]
    simp [Tower.frame]
  have hu := card_filter_add_card_filter_not (s := univ)
    (fun b : Tower.Dir L I => T.frame.row a = T.frame.row b)
  rw [he,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_univ,card_univ] at hu
  unfold others
  exact Nat.eq_sub_of_add_eq' hu

end
end AsymmetricCovering.Geometry.First

module
public import AsymmetricCovering.RegularLaw

/-! Multiplicity bounds for inputs of the second matching. -/
@[expose] public section
namespace AsymmetricCovering
open Finset
open scoped Classical
noncomputable section

theorem read_multiplicity {A B X : Type} [DecidableEq B] (S : Finset X) (D : Finset A)
    (f : X → A → B) (h : ∀ a ∈ D, Function.Injective (fun x => f x a)) (b : B) :
    (S.filter fun x => b ∈ D.image (f x)).card ≤ D.card := by
  let U := fun a => S.filter fun x => f x a = b
  have sub : (S.filter fun x => b ∈ D.image (f x)) ⊆ D.biUnion U := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,he⟩⟩
  have hu (a) (ha : a ∈ D) : (U a).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact h a ha ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum hu).trans (by simp)))

namespace Geometry.Tower
variable {F I K : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] (T : Tower F I K) {κ : I}

def pointMarks (κ : I) (z : Space I K) (w : K) :=
  univ.image (T.testMark κ z w)

def pointBlocks (κ : I) (z : Space I K) (w : K) :=
  univ.image (T.testBlock κ z w)

theorem point_marks_bound (hκ : κ ≠ 0) (z : Space I K) (W : Finset K) (b : Space I K) :
    (W.filter fun w => b ∈ T.pointMarks κ z w).card ≤ Fintype.card (Dir F I) := by
  refine (read_multiplicity W univ (fun w => T.testMark κ z w) ?_ b).trans card_univ.le
  intro a _ u v h
  exact (mark_height T.frame (T.mate_ne hκ a) z u).symm.trans
    ((congrArg second h).trans (mark_height T.frame (T.mate_ne hκ a) z v))

theorem point_blocks_bound (hκ : κ ≠ 0) (z : Space I K) (W : Finset K) (b : I × K) :
    (W.filter fun w => b ∈ T.pointBlocks κ z w).card ≤ Fintype.card (Dir F I) :=
  (read_multiplicity W univ (fun w => T.testBlock κ z w)
    (fun a _ => T.test_target hκ z a) b).trans card_univ.le

def lineMarks (κ : I) (z : Space I K) (w : K) (a : Dir F I) (x : K) :=
  ((univ.erase a).erase (T.mate κ a)).image (T.testMark κ (z + ray T.frame a x) w)

def lineBlocks (κ : I) (z : Space I K) (w : K) (a : Dir F I) (x : K) :=
  (univ.erase a).image (T.testBlock κ (z + ray T.frame a x) w)

theorem line_marks_bound (hκ : κ ≠ 0) (z : Space I K) (w : K) (a : Dir F I)
    (S : Finset K) (b : Space I K) :
    (S.filter fun x => b ∈ T.lineMarks κ z w a x).card ≤ Fintype.card (Dir F I) := by
  refine (read_multiplicity S ((univ.erase a).erase (T.mate κ a))
    (fun x => T.testMark κ (z + ray T.frame a x) w) ?_ b).trans (card_le_univ _)
  intro g hg
  obtain ⟨hm,hg⟩ := mem_erase.mp hg
  exact T.other_mark_inj hκ (mem_erase.mp hg).1 hm z w

theorem line_blocks_bound (hκ : κ ≠ 0) (z : Space I K) (w : K) (a : Dir F I)
    (S : Finset K) (b : I × K) :
    (S.filter fun x => b ∈ T.lineBlocks κ z w a x).card ≤ Fintype.card (Dir F I) := by
  refine (read_multiplicity S (univ.erase a)
    (fun x => T.testBlock κ (z + ray T.frame a x) w) ?_ b).trans (card_le_univ _)
  intro g hg x y he
  have hu : T.up κ ≠ 0 := by simp [hκ]
  have h := congrArg Prod.snd he
  simp only [testBlock,div_left_inj₀ hu,sub_right_inj] at h
  exact height_inj T.frame (mem_erase.mp hg).1 z h

end Geometry.Tower
end
end AsymmetricCovering

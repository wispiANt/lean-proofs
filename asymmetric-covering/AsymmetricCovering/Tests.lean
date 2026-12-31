module
public import AsymmetricCovering.Directions
import Mathlib.Tactic.Ring
open scoped Classical
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset
noncomputable section

variable {F I K : Type} [Field F] [Field I] [Field K] [Fintype I] [DecidableEq I]
variable (T : Tower F I K) {κ : I} {z : Space I K} {w : K}

omit [Fintype I] [DecidableEq I] in
theorem mate_ne (hκ : κ ≠ 0) (a : Dir F I) : a ≠ T.mate κ a :=
  fun h => T.mate_row hκ a (congrArg T.frame.row h)

theorem tests_along (hκ : κ ≠ 0) (a : Dir F I) (x : K) :
    T.testMark κ (z + ray T.frame a x) w a = T.testMark κ z w a ∧
    T.testBlock κ (z + ray T.frame a x) w a = T.testBlock κ z w a := by
  refine ⟨mark_along T.frame (T.mate_ne hκ a) z w x, ?_⟩
  simp [testBlock,height_translate]

theorem other_mark_inj (hκ : κ ≠ 0) {a g : Dir F I} (hga : g ≠ a)
    (hgb : g ≠ T.mate κ a) (z : Space I K) (w : K) :
    Function.Injective (fun x => T.testMark κ (z + ray T.frame a x) w g) := by
  apply mark_inj T.frame (T.mate_row hκ g) hga.symm
  intro he
  apply hgb
  rw [he,T.mate_mate]

variable [Fintype Fˣ]

theorem two_per_mark (hκ : κ ≠ 0) (hr : regular T.frame z w) (a : Dir F I) :
    (univ.filter fun b => T.testMark κ z w b = T.testMark κ z w a) =
      {a,T.mate κ a} := by
  ext b
  simp [T.equal_tests hκ hr]

theorem mark_count (hκ : κ ≠ 0) (hr : regular T.frame z w) :
    (univ.image (T.testMark κ z w)).card * 2 = Fintype.card (Dir F I) := by
  let f := T.testMark κ z w
  let S := univ.image f
  let U := fun m => univ.filter (fun a => f a = m)
  have hd : (↑S : Set (Space I K)).PairwiseDisjoint U := by
    intro m _ l _ hml
    exact disjoint_left.mpr fun a ha hb =>
      hml ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hall : S.biUnion U = univ := by
    ext a
    exact iff_of_true (mem_biUnion.mpr ⟨f a,mem_image_of_mem f (mem_univ a),
      mem_filter.mpr ⟨mem_univ a,rfl⟩⟩) (mem_univ a)
  have he (m : Space I K) (hm : m ∈ S) : (U m).card = 2 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    unfold U f
    rw [T.two_per_mark hκ hr,card_pair (T.mate_ne hκ a)]
  have h := card_biUnion hd
  rw [hall,card_univ,sum_congr rfl he,sum_const,smul_eq_mul] at h
  exact h.symm

theorem block_count (hκ : κ ≠ 0) (hr : regular T.frame z w) :
    (univ.image (T.testBlock κ z w)).card = Fintype.card (Dir F I) :=
  (card_image_of_injective _ (T.test_injective hκ hr.1 w)).trans card_univ

end
end AsymmetricCovering.Geometry.Tower

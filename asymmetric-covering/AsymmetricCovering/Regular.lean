module
public import AsymmetricCovering.Marks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
noncomputable section

variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]


variable (F : Frame I A K) {a b g l : A} {z : Space I K} {w : K}

def regular (z : Space I K) (w : K) := first z ≠ 0 ∧ ∀ g, w ≠ height F g z

def detects (z : Space I K) (a : A) :=
  (z (F.row a)).1 ≠ 0 ∧ (z (F.row a)).2 = F.slope a * (z (F.row a)).1

theorem mark_detect (hab : F.row a ≠ F.row b) (hr : regular F z w) :
    detects F (mark F a b z w - z) b := by
  have hn : offset F a b z w ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (hr.2 a))
      (sub_ne_zero.mpr (F.inj.ne (fun h => hab (congrArg F.row h.symm))))
  rw [mark_repr]
  have he (x y : K) : z + ray F a x + ray F b y - z = ray F a x + ray F b y := by abel
  rw [he]
  simp [detects,ray,hab.symm,hn]

omit [Fintype I] in
theorem detected_pair (hab : F.row a ≠ F.row b) {x y : K}
    (hd : detects F (ray F a x + ray F b y) g) : g = a ∨ g = b := by
  by_cases h : F.row g = F.row a
  · simp [detects,ray,h,hab] at hd
    exact Or.inl (F.inj (hd.2.resolve_right hd.1).symm)
  by_cases h' : F.row g = F.row b
  · simp [detects,ray,h',hab.symm] at hd
    exact Or.inr (F.inj (hd.2.resolve_right hd.1).symm)
  simp [detects,ray,h,h'] at hd

theorem detected_mark (hab : F.row a ≠ F.row b)
    (hd : detects F (mark F a b z w - z) g) : g = a ∨ g = b := by
  have he (x y : K) : z + ray F a x + ray F b y - z = ray F a x + ray F b y := by abel
  rw [mark_repr, he] at hd
  exact detected_pair F hab hd

theorem mark_unique (hab : F.row a ≠ F.row b) (hgl : F.row g ≠ F.row l)
    (hr : regular F z w) (he : mark F a b z w = mark F g l z w) :
    (a = g ∧ b = l) ∨ (a = l ∧ b = g) := by
  have hne : a ≠ b := fun h => hab (congrArg F.row h)
  have hb := mark_detect F hab hr
  have ha := mark_detect F hab.symm hr
  rw [mark_symm F hne.symm,he] at ha
  rw [he] at hb
  rcases detected_mark F hgl ha with hu|hu <;>
    rcases detected_mark F hgl hb with hv|hv
  · exact (hne (hu.trans hv.symm)).elim
  · exact Or.inl ⟨hu,hv⟩
  · exact Or.inr ⟨hu,hv⟩
  · exact (hne (hu.trans hv.symm)).elim

theorem mark_ne_foot (hab : a ≠ b) (hr : regular F z w) (g : A) :
    mark F a b z w ≠ foot F g z := by
  intro he
  have h := congrArg second he
  rw [mark_height F hab,foot_second] at h
  exact hr.2 g h

omit [DecidableEq I] in
theorem height_unique (hz : first z ≠ 0) :
    Function.Injective (fun a => height F a z) := by
  intro i j he
  exact F.inj (mul_right_cancel₀ hz (sub_right_inj.mp he))

open scoped Classical
omit [DecidableEq I] in
theorem irregular_targets [Fintype A] [DecidableEq K] (hz : first z ≠ 0)
    (W : Finset K) : (W.filter (fun u => ¬regular F z u)).card ≤ Fintype.card A := by
  classical
  have sub : W.filter (fun u => ¬regular F z u) ⊆ univ.image (fun a => height F a z) := by
    intro u hu
    by_contra hn
    exact (mem_filter.mp hu).2 ⟨hz,fun a he => hn (mem_image.mpr ⟨a,mem_univ _,he.symm⟩)⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_univ.le))

theorem irregular_line [Fintype A] [DecidableEq K] (hw : w ≠ height F a z)
    (W : Finset K) :
    (W.filter fun x => ¬regular F (z + ray F a x) w).card ≤ Fintype.card A := by
  classical
  let bad := fun g => if g = a then -first z else offset F g a z w
  have sub : (W.filter fun x => ¬regular F (z + ray F a x) w) ⊆ univ.image bad := by
    intro x hx
    by_contra hn
    apply (mem_filter.mp hx).2
    constructor
    · rw [first_add,first_ray]
      intro h
      exact hn (mem_image.mpr ⟨a,mem_univ _,by simp [bad]; linear_combination -h⟩)
    intro g hg
    rw [height_translate] at hg
    by_cases he : g = a
    · subst g; exact hw (by simpa using hg)
    apply hn
    refine mem_image.mpr ⟨g,mem_univ _,?_⟩
    rw [show bad g = offset F g a z w by simp [bad,he], offset,
      div_eq_iff (sub_ne_zero.mpr (F.inj.ne (Ne.symm he)))]
    rw [hg]; ring
  exact (card_le_card sub).trans (card_image_le.trans card_univ.le)
end
end AsymmetricCovering.Geometry

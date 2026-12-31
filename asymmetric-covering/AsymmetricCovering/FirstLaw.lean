module
public import AsymmetricCovering.FirstCounts
public import AsymmetricCovering.Unreserved
public import AsymmetricCovering.Cylinder
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 2048

/-! Ye Lemma 7, regular one-edge probabilities. Work at one fixed outer row.
Unused marks off the zero-sum space may be sampled independently. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]
variable (F : Frame I A K) {z : Space I K} {w : K}

def absent (S : Finset (Space I K)) (m : Space I K → Bool) := ∀ y ∈ S, m y = false

theorem eligibility {J W : Type} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
    (reserved : J → Space I K → Prop) (m : J → Space I K → Bool) (target : W → K)
    {p : ℕ} (h : J) (x : Space I K) (v : W) :
    (lineWeb F J).tile (p := p) (.inl ((h,x),v)) ⊆
      firstSet F reserved (fun j y => m j y = true) target ↔
        ¬reserved h x ∧ absent (allTests F x (target v)) (m h) := by
  rw [first_eligibility]
  simp only [absent,allTests,singles,doubles,forall_mem_union,forall_mem_image,ordered,
    mem_filter,mem_univ,true_and,true_implies,Prod.forall,Bool.not_eq_true,and_assoc]

omit [DecidableEq A] [Fintype K] in
theorem line_iff (a : A) (m : Space I K → Bool) :
    absent (fixedTests F z w a) m ↔ m (foot F a z) = false ∧
      ∀ b, F.row a ≠ F.row b → m (mark F a b z w) = false := by
  simp only [absent,fixedTests,forall_mem_insert,forall_mem_image,others,
    mem_filter,mem_univ,true_and]

variable (p : Space I K → Bool → ℝ) (hp : ∀ y, ∑ u, p y u = 1)
    (q : ℝ) (hq : ∀ y, p y false = q)

include hp hq in
omit [Fintype A] [DecidableEq A] [Field K] in
theorem absent_law (S : Finset (Space I K)) :
    prob p (absent S) = q ^ S.card :=
  cylinder p hp S (fun _ u => u = false) q (by intro y _; simp [hq])

include hp hq in
theorem point_probability (hr : regular F z w) (ρ : ℝ) :
    ρ * prob p (absent (allTests F z w)) =
      (ρ * prob p (absent (singles F z))) * q ^ pairs F := by
  rw [absent_law p hp q hq,absent_law p hp q hq,all_card F hr,singles_card F hr.1,
    pow_add,mul_assoc]

include hp hq in
theorem line_probability (hr : regular F z w) (ρ : ℝ) (a : A)
    {T : ℕ} (ht : (others F a).card + T = Fintype.card A) (ht' : 0 < T) :
    ρ * prob p (absent (allTests F z w)) =
      prob p (absent (fixedTests F z w a)) * (ρ * q ^ (pairs F + T - 1)) := by
  rw [absent_law p hp q hq,absent_law p hp q hq,all_card F hr,fixed_card F hr,
    mul_left_comm (q ^ _),← pow_add]
  congr 2
  omega

include hp hq in
theorem point_pair (hr : regular F z w) {v : K} (hv : regular F z v) (hne : w ≠ v) (ρ : ℝ) :
    ρ * prob p (absent (allTests F z w ∪ allTests F z v)) =
      (ρ * prob p (absent (singles F z))) * (q ^ pairs F * q ^ pairs F) := by
  have he : allTests F z w ∪ allTests F z v = allTests F z w ∪ doubles F z v := by
    ext y
    simp only [allTests,mem_union]
    tauto
  have hd : Disjoint (allTests F z w) (doubles F z v) :=
    disjoint_union_left.mpr ⟨doubles_disjoint F hv,double_target F hne⟩
  rw [he,absent_law p hp q hq,absent_law p hp q hq,card_union_of_disjoint hd,
    all_card F hr,doubles_card F hv,singles_card F hr.1,pow_add,pow_add]
  ring

end
end AsymmetricCovering.Geometry.First

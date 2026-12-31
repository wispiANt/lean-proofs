module
public import AsymmetricCovering.ReadSets
import Mathlib.Tactic.Ring
@[expose] public section
namespace AsymmetricCovering.Cells
open Finset
open scoped Classical
noncomputable section
variable {B U : Type} [Fintype B] [DecidableEq B] [Fintype U]

def event (S : Finset B) (E : (B → U) → Prop) :=
  ∀ x y, (∀ b ∈ S, x b = y b) → (E x ↔ E y)

theorem prob_and (p : B → U → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    {S T : Finset B} {E G : (B → U) → Prop}
    (he : event S E) (hg : event T G) (hd : Disjoint S T) :
    prob p (fun x => E x ∧ G x) = prob p E * prob p G := by
  let X := fun x => if E x then (1:ℝ) else 0
  let Y := fun x => if G x then (1:ℝ) else 0
  have hx : Local S X := fun x y h => by simp only [X,he x y h]
  have hy : Local T Y := fun x y h => by simp only [Y,hg x y h]
  have h := independent p S T X Y hx hy hd
  rw [total] at h
  simp only [X,Y,hp,prod_const_one,one_mul,mul_ite,mul_one,mul_zero] at h
  unfold prob
  rw [← h]
  refine sum_congr rfl fun x _ => ?_
  by_cases hg : G x <;> simp [hg]

end
end AsymmetricCovering.Cells

namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U]
variable (T : Tower F I K) {κ : I} {z : Space I K} {w : K}

def marksOK (κ : I) (z : Space I K) (w : K) (m : Space I K → Bool) :=
  ∀ a, m (T.testMark κ z w a) = true

def blocksOK (κ : I) (z : Space I K) (w : K) (c : I → U) (B : Exclusions F I K U) :=
  ∀ a : Dir F I, (a.2,c a.1) ∈ B (T.testBlock κ z w a)

theorem marks_local : event (T.pointMarks κ z w) (T.marksOK κ z w) := by
  intro m n h
  apply forall_congr'
  intro a
  rw [h _ (mem_image_of_mem _ (mem_univ a))]

omit [Fintype U] in
theorem blocks_local (c : I → U) : event (T.pointBlocks κ z w) (T.blocksOK κ z w c) := by
  intro B C h
  apply forall_congr'
  intro a
  rw [h _ (mem_image_of_mem _ (mem_univ a))]

def allowed (κ : I) (z : Space I K) (c : I → U)
    (y : (Space I K → Bool) × Exclusions F I K U) (w : K) : ℝ :=
  if ∀ a, T.passes κ z w c y.1 y.2 a then 1 else 0

variable [Fintype K]
def weights (p : Space I K → Bool → ℝ) (t : I × K → Set (Fˣ × U) → ℝ)
    (y : (Space I K → Bool) × Exclusions F I K U) := mass p y.1 * mass t y.2

variable (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1) (c : I → U)

theorem split_mean (w : K) :
    (∑ y, weights p t y * T.allowed κ z c y w) =
    prob p (T.marksOK κ z w) * prob t (T.blocksOK κ z w c) := by
  rw [Fintype.sum_prod_type]
  simp only [weights,allowed,mul_ite,mul_one,mul_zero]
  refine Eq.trans ?_ (joint_split (mass p) (mass t) (T.marksOK κ z w) (T.blocksOK κ z w c)
    (fun m B => ∀ a, T.passes κ z w c m B a) (fun _ _ => forall_and))
  unfold joint
  exact sum_congr rfl fun m _ => sum_congr rfl fun B _ => by congr 1

include hp ht in
theorem pair_mean (v w : K)
    (hm : Disjoint (T.pointMarks κ z v) (T.pointMarks κ z w))
    (hb : Disjoint (T.pointBlocks κ z v) (T.pointBlocks κ z w)) :
    (∑ y, weights p t y * (T.allowed κ z c y v * T.allowed κ z c y w)) =
    (∑ y, weights p t y * T.allowed κ z c y v) *
      (∑ y, weights p t y * T.allowed κ z c y w) := by
  rw [T.split_mean p t c v,T.split_mean p t c w,mul_mul_mul_comm,
      ← prob_and p hp T.marks_local T.marks_local hm,
      ← prob_and t ht (T.blocks_local c) (T.blocks_local c) hb]
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (joint_split (mass p) (mass t) _ _
    (fun m B => (∀ a, T.passes κ z v c m B a) ∧ (∀ a, T.passes κ z w c m B a))
    (fun m B => by simp only [passes,forall_and,marksOK,blocksOK]; tauto))
  unfold joint
  refine sum_congr rfl fun m _ => sum_congr rfl fun B _ => ?_
  simp only [weights,allowed]
  by_cases hv : ∀ a, T.passes κ z v c m B a <;> by_cases hw : ∀ a, T.passes κ z w c m B a <;> simp only [hv,hw,forall_const,true_and,and_false,false_and,↓reduceIte,mul_zero,mul_one]

end
end AsymmetricCovering.Geometry.Tower

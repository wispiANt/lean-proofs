module
public import AsymmetricCovering.Availability
public import AsymmetricCovering.PrefixPack
public import AsymmetricCovering.Reserved
import Mathlib.Tactic.Abel
set_option synthInstance.maxSize 4096

/-! A single allowed move in the cube realizes the recoded state increment. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Recode Prefix
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [AddCommGroup U]
  [DecidableEq I] [DecidableEq K] [DecidableEq F] [DecidableEq U]
  [Fintype I] [Fintype K]
variable {n Q L : ℕ} (T : Tower F I K) (e : Fin Q ≃ F) (g : Fin L ≃ U)
  (f : Word n → Fin Q × Fin L) (s : I × K → Seed F U)

def act (b : I × K) (a : Move F U) : Action F I K U :=
  ((b.1,a.1),T.up (T.scale a.1)*b.2,a.2)

def codeSum (x : Blocks (I × K) n) : F := ∑ b, firstCode e f (s b) (x b)

def stateSum (x : Blocks (I × K) n) : State I K U :=
  ∑ b : I × K, T.encode b.1 b.2 (firstCode e f (s b) (x b)) (shortCode e g f (s b) (x b))

theorem change_sum {B V X : Type} [DecidableEq B] [Fintype B] [AddCommGroup V]
    (v : B → X → V) (x : B → X) (b : B) (y : X) (d : V)
    (he : v b y - v b (x b) = d) :
    ∑ j, v j (Function.update x b y j) = (∑ j, v j (x j)) + d := by
  apply sub_eq_iff_eq_add'.mp
  rw [← sum_sub_distrib,sum_eq_single b]
  · simpa using he
  · intro j _ hj
    simp [hj]
  · simp

theorem product_move (x : Blocks (I × K) n) (b : I × K) (a : Move F U)
    (ha : a ∈ available e g f (x b) (s b)) :
    ∃ y : Blocks (I × K) n, reaches x y 1 ∧
      codeSum e f s y = codeSum e f s x + a.1 ∧
      T.stateSum e g f s y = T.stateSum e g f s x + T.delta (T.act b a) ∧
      ∀ j, j ≠ b → y j = x j := by
  obtain ⟨i,hi,hq,hu⟩ := realize e g f _ _ _ ha
  let z := insert i (x b)
  refine ⟨Function.update x b z,⟨?_,?_⟩,?_,?_,fun j hj => Function.update_of_ne hj _ _⟩
  · intro j
    by_cases hj : j = b
    · subst j; simp [z]
    · simp [hj]
  · rw [sum_eq_single b]
    · rw [Function.update_self,card_sdiff_of_subset (subset_insert _ _),card_insert_of_notMem hi]
      simp
    · intro j _ hj
      simp [hj]
    · simp
  · exact change_sum (fun j w => firstCode e f (s j) w) x b z _ (sub_eq_iff_eq_add'.mpr hq)
  · refine change_sum (fun j w => T.encode j.1 j.2 (firstCode e f (s j) w)
      (shortCode e g f (s j) w)) x b z _ ?_
    unfold z
    rw [hq,hu]
    exact T.encode_increment _ _ _ _ _ _

end
end AsymmetricCovering.Geometry.Tower

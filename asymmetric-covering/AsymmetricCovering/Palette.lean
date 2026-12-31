module
public import AsymmetricCovering.Duplicate
public import AsymmetricCovering.ProposalStream
public import AsymmetricCovering.JointBlocksStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Labeling
open scoped Classical
noncomputable section
variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [AddCommGroup U] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype K] [Fintype Iˣ] [Fintype U] [Fintype Ω]
variable (T : Tower F I K) {W W₀ : Finset K} {s₀ s₁ H : ℕ}
  (w : W) (e : (I × W × U) ≃ Fin H)

def indexAct (a : (I × K) × Recode.Move F U) := T.act a.1 a.2

theorem recoverAct (a : (I × K) × Recode.Move F U) :
    (T.address (indexAct T a), (indexAct T a).1.2, (indexAct T a).2.2) = a := by
  simp [address,indexAct,act,T.scale_ne,mul_div_cancel_left₀]

def code (c : Color I K U) : Fin H :=
  e (c.1, if h : c.2.1 ∈ W then ⟨c.2.1,h⟩ else w, c.2.2)

def readColor (y : Fin H) : Color I K U :=
  ((e.symm y).1,(e.symm y).2.1.val,(e.symm y).2.2)

theorem code_good (c : Color I K U) (hc : c.2.1 ∈ W) : readColor e (code w e c) = c := by
  simp [readColor,code,hc]

def label (r : Seed I U W W₀ s₀ s₁) (X : State I K U) (B : Exclusions F I K U) :=
  code w e (T.paint W₀ W r.1 (List.ofFn r.2.1) (List.ofFn r.2.2) X B)

def output (r : Seed I U W W₀ s₀ s₁) (X : State I K U) (B : Exclusions F I K U)
    (a : Action F I K U) := (a.1.2,readColor e (label T w e r (X+T.delta a) B))

theorem image_bound (r : Seed I U W W₀ s₀ s₁) (X : State I K U) (B : Exclusions F I K U)
    (P : Finset ((I × K) × Recode.Move F U)) :
    ((P.image (indexAct T)).image (output T w e r X B)).card ≤
      (P.image (T.frozen (label T w e r) X B)).card := by
  refine le_trans ?_ (card_image_le (s := P.image (T.frozen (label T w e r) X B))
    (f := fun y => (y.1,readColor e y.2)))
  rw [image_image,image_image]
  exact le_rfl

end
end AsymmetricCovering.Stream

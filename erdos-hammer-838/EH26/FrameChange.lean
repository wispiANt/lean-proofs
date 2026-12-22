module

public import EH26.FrameAtlas

/-! The transition atlas from rectangular coordinate matrices.
The change law used by soundness follows from the span equations. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std
variable {F A B : Type} [Field F]

theorem exchange (xs : List A) (ys : List B) (f : A → B → F) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    rw [total_nil]
    exact (total_zero _ _ (fun _ _ => rfl)).symm
  | cons i xs ih =>
    simp only [total_cons,ih,total_add]

abbrev Rect (F : Type) (n m : Nat) := Fin n → Col F m
variable {n m k : Nat}

def applyMat (D : Rect F n m) (V : Col F m) : Col F n :=
  fun i => total (List.finRange m) (fun j => D i j * V j)

def compose (D : Rect F n m) (C : Rect F m k) : Rect F n k :=
  fun i j => total (List.finRange m) (fun s => D i s * C s j)

theorem apply_compose (D : Rect F n m) (C : Rect F m k) (x : Col F k) :
    applyMat D (applyMat C x) = applyMat (compose D C) x := by
  funext i
  unfold applyMat compose
  simp only [← total_factor]
  rw [exchange (List.finRange m) (List.finRange k)
    (fun s j => D i s * (C s j * x j))]
  apply congrArg (total _)
  funext j
  rw [CommSemiring.mul_comm _ (x j),← total_factor]
  apply congrArg (total _)
  funext s
  grind

structure Matrices (F L Z Y : Type) [Field F] (n : Nat) where
  dim : L → Nat
  colors : List L
  full : ∀ c, c ∈ colors
  column : Nat → Z → Col F n
  frame : Y → Prop
  span : L → Col F n → Prop
  read : (c : L) → Y → Rect F (dim c) n
  write : (c : L) → Y → Rect F n (dim c)
  inverse : ∀ c y, frame y → compose (read c y) (write c y) = delta F
  recover : ∀ c y, frame y → ∀ v, span c v → applyMat (write c y) (applyMat (read c y) v) = v

variable {L Z Y : Type}

def Matrices.atlas (m : Matrices F L Z Y n) : Atlas F L Z Y where
  dim := m.dim
  colors := m.colors
  full := m.full
  frame := m.frame
  inSpan i c z := m.span c (m.column i z)
  coords c y i z := applyMat (m.read c y) (m.column i z)
  change c y y' := compose (m.read c y') (m.write c y)
  identity c y hy r s := by rw [m.inverse _ _ hy]
  transforms i c z y y' hy _ mem := by
    have h := apply_compose (m.read c y') (m.write c y)
      (applyMat (m.read c y) (m.column i z))
    rw [m.recover _ _ hy _ mem] at h
    exact h

end EH26.Frame

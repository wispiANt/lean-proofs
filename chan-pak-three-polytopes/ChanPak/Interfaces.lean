module

public import ChanPak.Base

@[expose] public section

open Set MeasureTheory
open scoped Classical
namespace ChanPak

def Padding (P : Marked) (m : ℕ) : Prop :=
  ∃ U : Marked, size U = m ∧ count U = count P ∧ deleted U = deleted P

def FiberVolume (P Q : Marked) (m : ℕ) : Prop :=
  ∀ p q d : ℝ, 0 < p → 0 < q → 0 ≤ d →
    volume.real (region P Q p q d) = volForm m (aa P Q m) (bb P Q m) p q d

def Geometric (P Q : Marked) (m : ℕ) : Prop :=
  let R := region P Q
  let A := R 2 1 1
  let B := R 1 2 1
  let D := R 1 1 0
  IsTURegion A ∧ IsTURegion B ∧ IsTURegion D ∧
  A ≠ B ∧ A ≠ D ∧ B ≠ D ∧
  (∀ S ∈ ({A,B,D} : Set (Set (Idx P Q → ℝ))), 0 ∈ S ∧ IsCompact S ∧ Convex ℝ S) ∧
  Module.finrank ℝ (Submodule.span ℝ A) = 2*m ∧
  Module.finrank ℝ (Submodule.span ℝ B) = 2*m ∧
  Module.finrank ℝ (Submodule.span ℝ D) = 2*m-1

end ChanPak

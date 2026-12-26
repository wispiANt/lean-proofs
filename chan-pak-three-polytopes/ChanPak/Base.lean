module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Analysis.Convex.Basic

@[expose] public section


/-! The common coordinate model for the Chan–Pak construction. -/
open MeasureTheory Set
noncomputable section
open scoped Classical
namespace ChanPak

structure Marked where
  carrier : Type
  [po : PartialOrder carrier]
  [finiteCarrier : Fintype carrier]
  mark : carrier
  minimal : IsMin mark

attribute [instance] Marked.po Marked.finiteCarrier

abbrev Rest (P : Marked) := {a : P.carrier // a ≠ P.mark}
def count (P : Marked) := Order.linearExtensionCount P.carrier
def deleted (P : Marked) := Order.linearExtensionCount (Rest P)
def size (P : Marked) := Fintype.card P.carrier
def padSize (P Q : Marked) := max 2 (max (size P) (size Q))
def CRLE (P Q : Marked) : Prop := count P * deleted Q = deleted P * count Q

abbrev Idx (P Q : Marked) := (Rest P ⊕ Rest Q) ⊕ Bool
variable {P Q : Marked}
def u (i : Rest P) : Idx P Q := .inl (.inl i)
def v (j : Rest Q) : Idx P Q := .inl (.inr j)
def w : Idx P Q := .inr false
def z : Idx P Q := .inr true

def region (P Q : Marked) (p q d : ℝ) : Set (Idx P Q → ℝ) :=
  {f | (∀ i : Rest P, f (u i) ∈ Icc 0 p) ∧
       (∀ j : Rest Q, f (v j) ∈ Icc 0 q) ∧
       Antitone (fun i : Rest P => f (u i)) ∧
       Monotone (fun j : Rest Q => f (v j)) ∧
       f w ∈ Icc 0 (p+q) ∧
       (∀ i : Rest P, P.mark < i.val → f (u i) ≤ f w) ∧
       (∀ j : Rest Q, Q.mark < j.val → f w - f (v j) ≤ p) ∧
       f z ∈ Icc 0 d}

def IsTURegion {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) : Prop :=
  ∃ (r : ℕ) (M : Matrix (Fin r) ι ℤ) (b : Fin r → Fin 4),
    M.IsTotallyUnimodular ∧ S = {f | ∀ i, ∑ j : ι, (M i j : ℝ) * f j ≤ (b i).val}
    -- The entries of b are in {0,1,2,3}.

def aa (P Q : Marked) (m : ℕ) : ℝ :=
  (count P : ℝ) * deleted Q / ((m.factorial : ℝ) * (m-1).factorial)
def bb (P Q : Marked) (m : ℕ) : ℝ :=
  (deleted P : ℝ) * count Q / ((m.factorial : ℝ) * (m-1).factorial)
def volForm (m : ℕ) (a b p q d : ℝ) : ℝ :=
  d * (a * p^m * q^(m-1) + b * p^(m-1) * q^m)

end ChanPak

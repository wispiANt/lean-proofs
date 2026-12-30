module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

open scoped BigOperators
@[expose] public noncomputable section
namespace QuadraticSigns
open Classical
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def prob (P : Cube n → Prop) : ℝ :=
  (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card (Cube n)

def form (B : Mat n) (x : Cube n) : ℝ :=
  ∑ i, ∑ j, sign (x i) * B i j * sign (x j)

def centered (B : Mat n) (x : Cube n) := form B x - B.trace

def extremal (f : Cube n → ℝ) : Prop :=
  ∃ (ι : Fin 4 ↪ Fin n) (σ : Cube 4) (a b c : ℝ),
    0 < a+b+c ∧ 2*a ≤ a+b+c ∧ 2*b ≤ a+b+c ∧ 2*c ≤ a+b+c ∧
    ∀ x, let y := fun i => sign (σ i) * sign (x (ι i))
         f x = a*(y 0*y 1 + y 2*y 3) + b*(y 0*y 2 + y 1*y 3) +
           c*(y 0*y 3 + y 1*y 2)

theorem strictSigns (B : Mat n) (hs : (∀ i j, B i j = B j i)) (hn : ∃ x, centered B x ≠ 0) :
    1/8 ≤ prob (fun x => centered B x > 0) ∧
    1/8 ≤ prob (fun x => centered B x < 0) := by sorry

theorem equalitySigns (B : Mat n) (hs : (∀ i j, B i j = B j i)) (hn : ∃ x, centered B x ≠ 0) :
    (prob (fun x => centered B x > 0) = 1/8 ↔ extremal (centered B)) ∧
    (prob (fun x => centered B x < 0) = 1/8 ↔ extremal (fun x => -centered B x)) := by sorry

theorem sharp :
    ∃ B : Mat 4, (∀ i j, B i j = B j i) ∧ (∃ x, centered B x ≠ 0) ∧
      prob (fun x => centered B x > 0) = 1/8 ∧
      prob (fun x => centered (-B) x < 0) = 1/8 := by sorry

theorem closedSigns (B : Mat n) (hs : (∀ i j, B i j = B j i)) :
    2/15 < prob (fun x => form B x ≤ B.trace) ∧
    2/15 < prob (fun x => form B x ≥ B.trace) := by sorry
end QuadraticSigns

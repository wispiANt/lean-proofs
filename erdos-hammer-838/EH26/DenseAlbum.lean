module

public import EH26.DenseReading

/-! Ordinary data independent of any sampled band. The actual padded
clock supplies all four compatibility proofs below. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws
open Geo.Words.Game.Marker

variable {X P : Type} {k d N : Nat}

structure Album (s : Laws.Source X k d) (N : Nat) (P : Type) where
  prior : Nat → X → P
  read : Nat → X → Reading
  hours : s.slots = List.range N
  access : ∀ a < N, ∃ j js, s.inst a = j::js ∧
    ∀ x, Occurs s.L x → ∀ y, Occurs s.L y → s.hist j x = s.hist j y → prior a x = prior a y
  exit : ∀ a, a+1 < N → ∀ x, Occurs s.L x → ∀ y, Occurs s.L y →
    prior (a+1) x = prior (a+1) y →
    (read a x).obs.see (s.label x) = (read a y).obs.see (s.label y)
  nested : ∀ a b, a < b → b < N → ∀ x, Occurs s.L x →
    ∀ p ∈ (read b x).light, (read a x).obs.see p = (read a x).obs.see (s.label x)

end EH26.Dense

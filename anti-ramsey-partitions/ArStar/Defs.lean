module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

@[expose] public section

/-! Definitions for Question 6.1 of Janjić, Kamčev and Tukara, arXiv 2612.30376v1. -/

namespace ArStar

open Finset

/-- `f` (on the proper nonempty subsets of `Fin r`; other values are irrelevant) has a rainbow
partition: a partition of the ground set into at least two parts with pairwise distinct colours. -/
def HasRainbowPartition {r : ℕ} (f : Finset (Fin r) → ℕ) : Prop :=
  ∃ P : Finpartition (univ : Finset (Fin r)),
    2 ≤ P.parts.card ∧ Set.InjOn f (P.parts : Set (Finset (Fin r)))

/-- Number of colours used by `f` on the proper nonempty subsets of `Fin r`. -/
def numColours {r : ℕ} (f : Finset (Fin r) → ℕ) : ℕ :=
  ((univ.filter fun S : Finset (Fin r) => S ≠ ∅ ∧ S ≠ univ).image f).card

/-- `ar*(r)`: the largest number of colours without a rainbow partition. -/
noncomputable def arStar (r : ℕ) : ℕ :=
  sSup {n | ∃ f : Finset (Fin r) → ℕ, ¬ HasRainbowPartition f ∧ numColours f = n}

/-- `φ` (on the nonzero residues mod `m`; the value at `0` is irrelevant) has a rainbow zero-sum
sequence: `x₁,…,x_t`, `t ≥ 1`, all nonzero, pairwise distinct colours, sum `0`. -/
def HasRainbowZeroSum {m : ℕ} (φ : ZMod m → ℕ) : Prop :=
  ∃ (t : ℕ) (x : Fin t → ZMod m), 0 < t ∧ (∀ i, x i ≠ 0) ∧
    Function.Injective (fun i => φ (x i)) ∧ ∑ i, x i = 0

/-- `c(m)`: the largest number of colours on the nonzero residues without a rainbow zero-sum
sequence (`c(1) = 0`, since there are no nonzero residues). -/
noncomputable def cZ (m : ℕ) : ℕ :=
  sSup {n | ∃ φ : ZMod m → ℕ, ¬ HasRainbowZeroSum φ ∧ (φ '' {x | x ≠ 0}).ncard = n}

end ArStar

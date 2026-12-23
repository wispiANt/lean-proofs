module

/-
Question 6.1 of I. Janjić, N. Kamčev and T. P. Tukara, arXiv:2612.30376v1, p. 14: is
`ar*(r) ≤ C(r-1, ⌈r/2⌉) + c(⌈r/2⌉)` for every `r ≥ 5`? The reverse inequality is Theorem 4.3 there.

Credit. The question is due to Janjić, Kamčev and Tukara. S. Li and H. Zheng (arXiv:2612.34666, p. 18)
state that they are working on the same question and expect a positive answer.
-/
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! # Definitions and statements, without proofs -/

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

/-- **Question 6.1.** The answer is yes, for every `r ≥ 5`. -/
theorem question_six_one (r : ℕ) (hr : 5 ≤ r) :
    arStar r ≤ (r - 1).choose ⌈(r : ℚ) / 2⌉₊ + cZ ⌈(r : ℚ) / 2⌉₊ := by
  sorry

/-- **Theorem 4.3** of the paper, the reverse inequality. -/
theorem theorem_four_three (r : ℕ) (hr : 1 ≤ r) :
    (r - 1).choose ⌈(r : ℚ) / 2⌉₊ + cZ ⌈(r : ℚ) / 2⌉₊ ≤ arStar r := by
  sorry

/-- The exact value of `ar*(r)` for `r ≥ 5`. -/
theorem arStar_eq (r : ℕ) (hr : 5 ≤ r) :
    arStar r = (r - 1).choose ⌈(r : ℚ) / 2⌉₊ + cZ ⌈(r : ℚ) / 2⌉₊ := by
  sorry

end ArStar

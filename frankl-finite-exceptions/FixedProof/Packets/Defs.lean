module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# Definitions of the statements

These definitions describe packet scores and their distributions.
-/

open Finset

namespace Mod16

/-- mean over a finite set with the uniform weight -/
noncomputable def mean {α : Type*} [Fintype α] (g : α → ℝ) : ℝ := (∑ x, g x) / Fintype.card α

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- score of a word: one letter from every packet `p` -/
def score (v : ι → Fin r → ℝ) (x : ι → Fin r) : ℝ := ∑ p, v p (x p)

/-- mean of `g` over the words with letter `j` in packet `p` -/
noncomputable def condMean (g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : ℝ :=
  (∑ x with x p = j, g x) / #{x : ι → Fin r | x p = j}

/-- projection to constants plus sums of functions of single letters -/
noncomputable def P₁ (g : (ι → Fin r) → ℝ) (x : ι → Fin r) : ℝ := mean g + ∑ p, (condMean g p (x p) - mean g)

/-- `1_A - 1_{V ≥ 0}` -/
noncomputable def diff (v : ι → Fin r → ℝ) (A : Set (ι → Fin r)) (x : ι → Fin r) : ℝ :=
  A.indicator 1 x - {y | 0 ≤ score v y}.indicator 1 x

/-- The tests of Lemma 48: `A i` is the set of words accepted by `f_i`. -/
structure Tests (v : ι → Fin r → ℝ) (δ : ℝ) (A : Fin r → Set (ι → Fin r)) : Prop where
  /-- `f_i` increases with the score in every packet -/
  mono : ∀ i x y, (∀ p, x p = y p ∨ v p (x p) < v p (y p)) → x ∈ A i → y ∈ A i
  /-- `f_i` agrees with `V ≥ 0` unless `-δ ≤ V ≤ (r-1)δ` -/
  agree : ∀ i x, ¬ (-δ ≤ score v x ∧ score v x ≤ (r - 1) * δ) → (x ∈ A i ↔ 0 ≤ score v x)
  /-- the tests never all accept words that partition every packet -/
  forbidden : ¬ ∃ W : Fin r → ι → Fin r, (∀ p, Function.Injective fun i => W i p) ∧ ∀ i, W i ∈ A i
end

/-! ### Lemma 49 -/

section
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- mean over the uniform `d`-sets of labels -/
noncomputable def sliceMean (d : ℕ) (g : Finset Λ → ℝ) : ℝ := (∑ X ∈ powersetCard d univ, g X) / #(powersetCard d (univ : Finset Λ))

/-- constants plus linear functions of `X` -/
def Affine (l : Finset Λ → ℝ) : Prop := ∃ (c₀ : ℝ) (c : Λ → ℝ), ∀ X, l X = c₀ + ∑ x ∈ X, c x

/-- `h` is the projection `Π_{≤1} g` on the `d`-sets -/
def IsProj (d : ℕ) (g h : Finset Λ → ℝ) : Prop := Affine h ∧ ∀ l, Affine l → sliceMean d (fun X => (g X - h X) * l X) = 0

variable {H κ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ] {r : ℕ}

/-- The row of a design. The labels are placed by a bijection `σ` on the positions `H` (the set `S`) and `κ × Fin r`
(packets of `r` labels). The row consists of the labels at `S₀ ⊆ H` (the set `S'`) and one letter `ω k` of every packet. -/
def row (S₀ : Finset H) (σ : H ⊕ κ × Fin r ≃ Λ) (ω : κ → Fin r) : Finset Λ :=
  (S₀.disjSum (univ.image fun k => (k, ω k))).map σ.toEmbedding

/-- `V_free`: the part of `c(X)` from the packets, centred in each packet -/
noncomputable def free (c : Λ → ℝ) (σ : H ⊕ κ × Fin r ≃ Λ) (ω : κ → Fin r) : ℝ :=
  ∑ k, (c (σ (Sum.inr (k, ω k))) - (∑ j, c (σ (Sum.inr (k, j)))) / r)

/-- `1_{c(X) ≥ 0} - 1_{V_free ≥ 0}` -/
noncomputable def flip (c : Λ → ℝ) (S₀ : Finset H) (σ : H ⊕ κ × Fin r ≃ Λ) (ω : κ → Fin r) : ℝ :=
  (if 0 ≤ ∑ x ∈ row S₀ σ ω, c x then 1 else 0) - if 0 ≤ free c σ ω then 1 else 0
end

end Mod16

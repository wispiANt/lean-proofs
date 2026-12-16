module

public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Independent statements for the Grassmann product and width theorems. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT

abbrev Gr (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {A : Submodule K V // finrank K A = k}

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ}

instance instGrFintype : Fintype (Gr K V k) := by
  letI : Finite V := Module.finite_of_finite K
  letI : Finite (Submodule K V) := Finite.of_injective (fun A : Submodule K V => (A : Set V)) SetLike.coe_injective
  exact Fintype.ofFinite _

def star (k : ℕ) (P : Submodule K V) : Finset (Gr K V k) :=
  univ.filter fun A => P ≤ A.val

def inside (k : ℕ) (D : Submodule K V) : Finset (Gr K V k) :=
  univ.filter fun A => A.val ≤ D

/-- The Gaussian coefficient counting the rank-`k` subspaces of `K^n`. -/
def gaussian (K : Type) [Field K] [Fintype K] (n k : ℕ) : ℕ :=
  Fintype.card (Gr K (Fin n → K) k)

end FT
end

open Module Finset
open scoped Classical
namespace FT
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r : ℕ} {k : Fin r → ℕ}

local notation "n" => finrank K V

/-- Nontrivial common intersection for every transversal. -/
def CrossIntersecting (F : ∀ i, Finset (Gr K V (k i))) : Prop :=
  ∀ A : ∀ i, Gr K V (k i), (∀ i, A i ∈ F i) →
    1 ≤ finrank K (⨅ i, (A i).val : Submodule K V)

variable (F : ∀ i, Finset (Gr K V (k i)))

/-- The two extremal constructions, with the hyperplane option restricted to
two slots of equal half-rank. -/
def Extremal (F : ∀ i, Finset (Gr K V (k i))) : Prop :=
  (∃ P : Gr K V 1, ∀ i, F i = star (k i) P.val) ∨
  (r = 2 ∧ ∃ D : Submodule K V, finrank K D + 1 = n ∧
    ∀ i, 2 * k i = n ∧ F i = inside (k i) D)

/-- Frankl–Tokushige (2016), Conjecture 8.1. -/
theorem mixed_bound (hr : 2 ≤ r)
    (hrank : ∀ i, 1 ≤ k i ∧ k i < n)
    (hdim : ∀ i, r * k i ≤ (r-1) * n)
    (hc : CrossIntersecting F) :
    (∏ i, (F i).card) ≤ ∏ i, gaussian K (n-1) (k i-1) := by sorry

/-- Classification at the sharp mixed-rank bound. -/
theorem mixed_equality (hr : 2 ≤ r)
    (hrank : ∀ i, 1 ≤ k i ∧ k i < n)
    (hdim : ∀ i, r * k i ≤ (r-1) * n)
    (hc : CrossIntersecting F) :
    (∏ i, (F i).card) = (∏ i, gaussian K (n-1) (k i-1)) ↔ Extremal F := by sorry

/-- Every line supplies an extremizer, for any admissible rank vector. -/
theorem star_attains (k : Fin r → ℕ) (P : Gr K V 1) (hr : 2 ≤ r)
    (hrank : ∀ i, 1 ≤ k i ∧ k i < n)
    (hdim : ∀ i, r * k i ≤ (r-1) * n) :
    CrossIntersecting (k := k) (fun i => star (k i) P.val) ∧
    (∏ i, (star (k i) P.val).card) = ∏ i, gaussian K (n-1) (k i-1) := by sorry

variable {a : ℕ}

/-- Both slots can use the entire level inside any fixed hyperplane at half rank. -/
theorem hyperplane_attains (D : Submodule K V) (hD : finrank K D + 1 = n)
    (ha : 1 ≤ a) (hh : 2 * a = n) :
    CrossIntersecting (k := fun _ : Fin 2 => a) (fun _ => inside a D) ∧
    (inside a D).card ^ 2 = gaussian K (n-1) (a-1) ^ 2 := by sorry

variable (G : Fin r → Finset (Gr K V a))

/-- Shimizu–Tokushige Conjecture 2, specializing only the ranks. -/
theorem shimizu_tokushige (hr : 2 ≤ r) (ha : 1 ≤ a) (han : a < n)
    (hdim : r * a ≤ (r-1) * n) (hc : CrossIntersecting (k := fun _ => a) G) :
    (∏ i, (G i).card) ≤ gaussian K (n-1) (a-1) ^ r := by sorry

/-- The common hyperplane alternative survives precisely at the two-slot boundary. -/
theorem shimizu_tokushige_equality (hr : 2 ≤ r) (ha : 1 ≤ a) (han : a < n)
    (hdim : r * a ≤ (r-1) * n) (hc : CrossIntersecting (k := fun _ => a) G) :
    (∏ i, (G i).card) = gaussian K (n-1) (a-1) ^ r ↔
      (∃ P : Gr K V 1, ∀ i, G i = star a P.val) ∨
      (r = 2 ∧ 2 * a = n ∧ ∃ D : Submodule K V, finrank K D + 1 = n ∧
        ∀ i, G i = inside a D) := by sorry

omit [Fintype K] in
/-- Degenerate extension. If a zero rank is allowed,
some family is empty. Taking the corresponding star size to be zero then
gives equality automatically, without the positive-rank classification. -/
theorem zero_rank (hc : CrossIntersecting F) {j : Fin r} (hj : k j = 0) :
    (∏ i, (F i).card) = 0 := by sorry

end FT

namespace FT
variable {k n : ℕ}

/-- The standard product formula for a Gaussian coefficient, with no division. -/
theorem gaussian_product (K : Type) [Field K] [Fintype K] (hn : k ≤ n) :
    gaussian K n k * (∏ i ∈ range k, (Fintype.card K ^ (k-i) - 1)) =
      ∏ i ∈ range k, (Fintype.card K ^ (n-i) - 1) := by sorry

end FT

noncomputable section
open Module Finset Real FT
open scoped Classical

def FT.qnum (q : ℝ) (k : ℕ) : ℝ := (q^k - 1)/(q-1)

namespace Width

def bracket (q x : ℝ) := (q ^ x - 1) / (q - 1)

def B (q : ℝ) (d : ℕ) (x : ℝ) :=
  ∏ i ∈ range d, bracket q (x-i) / qnum q (i+1)

def slope (q : ℝ) (d : ℕ) (x : ℝ) :=
  ∑ i ∈ range d, q ^ (x-i) / (q ^ (x-i) - 1)

section
variable {q : ℝ}

theorem gaussian_real (hq : 1 < q) (d : ℕ) (x : ℝ) :
    B q d x = ∏ i ∈ range d, (q^x-q^i)/(q^d-q^i) := by sorry

end

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r d : ℕ} {j : Fin r → ℕ}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

def CrossUnion (F : ∀ i, Finset (Gr K V (j i))) : Prop :=
  ∀ A : ∀ i, Gr K V (j i), (∀ i, A i ∈ F i) →
    (⨆ i, (A i).val : Submodule K V) ≠ ⊤

structure HasWidth {k : ℕ} (F : Finset (Gr K V k)) (w : ℝ) : Prop where
  lo : ↑k ≤ w
  hi : w ≤ ↑(n)
  count : B q k w = F.card

def Extremal (F : ∀ i, Finset (Gr K V (j i))) : Prop :=
  (∃ H : Submodule K V, finrank K H + 1 = n ∧ ∀ i, F i = inside (j i) H) ∨
  (r = 2 ∧ ∃ P : Gr K V 1, ∀ i, 2*j i = n ∧ F i = star (j i) P.val)

/-- The unique inverse on [d,n] for a nonempty family of positive rank.
We use zero on empty families and leave rank zero outside the theorem. -/
def width (F : Finset (Gr K V d)) : ℝ :=
  if 0 < d ∧ F.Nonempty then Classical.epsilon (HasWidth F) else 0

def factor (F : Finset (Gr K V d)) : ℝ :=
  ((F.card:ℝ) / gaussian K (n-1) d) ^ (1 / slope q d (↑(n)-1))

theorem width_spec {F : Finset (Gr K V d)} (hd : 0 < d) (hf : F.Nonempty) :
    HasWidth F (width F) := by sorry

theorem width_unique {F : Finset (Gr K V d)} (hd : 0 < d) {x : ℝ} (h : HasWidth F x) :
    width F = x := by sorry

omit [FiniteDimensional K V] in
theorem width_empty : width (∅ : Finset (Gr K V d)) = 0 := by sorry

variable (F : ∀ i, Finset (Gr K V (j i)))

theorem nonempty (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, n ≤ r*j i) (hc : CrossUnion F) (hf : ∀ i, (F i).Nonempty) :
    (∑ i, width (F i)) ≤ (r:ℝ)*(↑(n)-1) ∧
    ((∑ i, width (F i)) = (r:ℝ)*(↑(n)-1) ↔ Extremal F) ∧
    (Extremal F ↔ ∀ i, width (F i) = ↑(n)-1) := by sorry

theorem extremal_cross (hj : ∀ i, j i ≤ n) (h : Extremal F) : CrossUnion F := by sorry

theorem extremal_ne (hj : ∀ i, 0 < j i ∧ j i < n) (h : Extremal F) :
    ∀ i, (F i).Nonempty := by sorry

theorem shimizu_tokushige (F : Fin r → Finset (Gr K V d)) (hr : 3 ≤ r)
    (hd : r ≤ d) (hl : d+1 ≤ n) (hu : n ≤ r*d)
    (hc : CrossUnion (j := fun _ => d) F) :
    (∑ i, width (F i)) ≤ (r:ℝ)*(↑(n)-1) ∧
    ((∑ i, width (F i)) = (r:ℝ)*(↑(n)-1) ↔
      ∃ H : Submodule K V, finrank K H + 1 = n ∧ ∀ i, F i = inside d H) := by sorry

theorem empty_slot (hj : ∀ i, 0 < j i ∧ j i < n) {i : Fin r} (hi : F i = ∅) :
    (∑ k, width (F k)) ≤ ((r:ℝ)-1)*↑(n) ∧
    ((∑ k, width (F k)) = ((r:ℝ)-1)*↑(n) ↔ ∀ k, k ≠ i → F k = univ) := by sorry

theorem including_empty (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, n ≤ r*j i) (hc : CrossUnion F) (hnr : r ≤ n) :
    (∑ i, width (F i)) ≤ (r:ℝ)*(↑(n)-1) ∧
    ((∑ i, width (F i)) = (r:ℝ)*(↑(n)-1) ↔ Extremal F ∨
      (n = r ∧ ∃ i, F i = ∅ ∧ ∀ k, k ≠ i → F k = univ)) := by sorry

theorem empty_counterexample (hj : ∀ i, 0 < j i ∧ j i < n) (hn : n < r) (i : Fin r) :
    let G : ∀ k, Finset (Gr K V (j k)) := fun k => if k = i then ∅ else univ
    CrossUnion G ∧ (r:ℝ)*(↑(n)-1) < ∑ k, width (G k) := by sorry

theorem weighted (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, n ≤ r*j i) (hc : CrossUnion F) :
    (∏ i, factor (F i)) ≤ 1 ∧ ((∏ i, factor (F i)) = 1 ↔ Extremal F) := by sorry

theorem weighted_star (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, r*j i ≤ (r-1)*n) (hc : CrossIntersecting F) :
    let P := ∏ i, ((F i).card / (gaussian K (n-1) (j i-1):ℝ)) ^
      (1 / slope q (n-j i) (↑(n)-1))
    P ≤ 1 ∧ (P = 1 ↔ FT.Extremal F) := by sorry

end Width

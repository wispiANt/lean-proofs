module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace BrualdiShen

abbrev Board (m n : ℕ) := Fin m → Fin n → ℤ

variable {m n : ℕ}

def IsSign (z : ℤ) : Prop := z = 1 ∨ z = -1

structure Balanced (A : Board m n) : Prop where
  signs : ∀ i x, IsSign (A i x)
  rows : ∀ i, ∑ x, A i x = 0
  cols : ∀ x, ∑ i, A i x = 0

/-- T records a rectangle from each of its four corners. Swapping either
axis preserves membership. Each cell has exactly one diagonally opposite
corner, so the underlying four-cell sets partition the whole board. -/
def Tiles (A : Board m n) : Prop :=
  ∃ T : Fin m → Fin m → Fin n → Fin n → Prop,
    (∀ i j x y, T i j x y →
      i ≠ j ∧ x ≠ y ∧ IsSign (A i x) ∧ A j x = -A i x ∧ A i y = -A i x ∧
      A j y = A i x ∧ T j i x y ∧ T i j y x) ∧
    ∀ i x, ∃! p : Fin m × Fin n, T i p.1 x p.2

def Paired (B : Board m n) : Prop :=
  (∃ r : Fin m → Fin m, Function.Involutive r ∧
    (∀ i, r i ≠ i) ∧ ∀ i x, B (r i) x = -B i x) ∧
  (∃ c : Fin n → Fin n, Function.Involutive c ∧
    (∀ x, c x ≠ x) ∧ ∀ i x, B i (c x) = -B i x)

def SignedStaircase (B : Board m n) : Prop :=
  ∃ (r : Fin m → ℤ) (c : Fin n → ℤ), (∀ i, IsSign (r i)) ∧ (∀ x, IsSign (c x)) ∧
    ∀ x y, let S := fun z => {i | r i * B i z * c z = -1}
           S x ⊆ S y ∨ S y ⊆ S x

def edits (A B : Board m n) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n => A p.1 p.2 ≠ B p.1 p.2).card

theorem long_board (hm : 0 < m) (hn : 0 < n) (em : Even m) (en : Even n)
    (hle : m ≤ n) (A : Board m n) (hA : Balanced A) (hlong : m^6 ≤ 2*n) :
    Tiles A := by
  sorry

theorem counterexample_stability :
    ∃ M : ℕ, ∀ {m n : ℕ}, 0 < m → 0 < n → Even m → Even n → m ≤ n → M ≤ m →
      ∀ A : Board m n, Balanced A → ¬ Tiles A →
        2*n < m^6 ∧ ∃ B : Board m n, Balanced B ∧ Paired B ∧ SignedStaircase B ∧
          m * edits A B ^ 400000 ≤ (390*m*n)^400000 := by
  sorry

end BrualdiShen

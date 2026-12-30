module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace TPD

abbrev V (m : ℕ) := Fin (m - 1) ⊕ Fin (m + 1)

def side {a b : ℕ} : Fin a ⊕ Fin b → ℤ
  | .inl _ => -1
  | .inr _ => 1

def adj {a b : ℕ} (x y : Fin a ⊕ Fin b) : Prop :=
  x ≠ y ∧ side x = side y

def realizes {a b d : ℕ} (t : ℕ) (f : (Fin a ⊕ Fin b) → Fin d → ℤ) : Prop :=
  ∀ x y, x ≠ y → (adj x y ↔ t ≤ hammingDist (f x) (f y))

/-- Square sign matrix of order 2m for m ≥ 3, with one column singled out. -/
def hadamard (m : ℕ) : Prop :=
  ∃ H : V m → Option (Fin (2*m - 1)) → ℤ,
    (∀ x j, H x j = 1 ∨ H x j = -1) ∧
    ∀ x y, x ≠ y → ∑ j, H x j * H y j = 0

theorem six :
    ¬ ∃ (t d : ℕ) (f : (Fin 2 ⊕ Fin 4) → Fin d → ℤ),
      t ≤ 3 ∧ ∀ u v, u ≠ v → (adj u v ↔ t ≤ hammingDist (f u) (f v)) := by
  sorry

theorem four : ∃ (d : ℕ) (f : (Fin 2 ⊕ Fin 4) → Fin d → ℤ), realizes 4 f := by
  sorry

theorem family (m : ℕ) (hm : 3 ≤ m) (ho : m % 2 = 1) :
    ¬ ∃ (t d : ℕ) (f : V m → Fin d → ℤ), t ≤ m ∧ realizes t f := by
  sorry

theorem transfer (m : ℕ) (hm : 3 ≤ m) :
    (∃ (d : ℕ) (f : V m → Fin d → ℤ), realizes m f) ↔ hadamard m := by
  sorry

end TPD

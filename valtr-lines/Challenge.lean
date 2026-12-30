module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Convex.Hull

@[expose] public section
noncomputable section
namespace Valtr

abbrev Pt := ℝ × ℝ

def length2 (x y : ℝ) := Real.sqrt (x^2 + y^2)

def gap (p q : Pt) := length2 (p.1 - q.1) (p.2 - q.2)

/-- Canonical affine equations y = a x + b or x = b. -/
inductive Line where
  | graph (a b : ℝ)
  | vertical (b : ℝ)

def Line.onLine (p : Pt) : Line → Prop
  | .graph a b => p.2 = a * p.1 + b
  | .vertical b => p.1 = b

def Line.distance (p : Pt) : Line → ℝ
  | .graph a b => |p.2 - a * p.1 - b| / length2 1 a
  | .vertical b => |p.1 - b|

def Line.dir : Line → Pt
  | .graph a _ => (1,a)
  | .vertical _ => (0,1)

/-- Principal arcsine of the absolute normalized determinant, in [0, π/2]. -/
def acute (u v : Pt) :=
  Real.arcsin (|u.1*v.2 - v.1*u.2| / (length2 u.1 u.2 * length2 v.1 v.2))

def apart (n : ℕ) (P : Finset Pt) (L M : Line) : Prop :=
  1 / (n : ℝ) ≤ acute L.dir M.dir ∨
  ¬ ∃ p ∈ convexHull ℝ (P : Set Pt),
    L.distance p ≤ 1 / Real.sqrt n ∧ M.distance p ≤ 1 / Real.sqrt n

def dense (D : ℝ) (n : ℕ) (P : Finset Pt) : Prop :=
  P.card = n ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    1 ≤ gap p q ∧ gap p q ≤ D * Real.sqrt n

def family (c : ℝ) (n : ℕ) (P : Finset Pt) (F : Finset Line) : Prop :=
  c * (n : ℝ)^2 ≤ F.card ∧ ∀ L ∈ F, ∀ M ∈ F, L ≠ M → apart n P L M

theorem long_witnesses (D : ℝ) (hD : 1 ≤ D) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ P : Finset Pt, dense D n P →
        ∃ F : Finset Line, family c n P F ∧ ∀ L ∈ F,
          ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L.onLine p ∧ L.onLine q ∧
            η * Real.sqrt n ≤ gap p q := by
  sorry

theorem valtr (D : ℝ) (hD : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ P : Finset Pt, dense D n P →
        ∃ F : Finset Line, family c n P F ∧ ∀ L ∈ F,
          ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L.onLine p ∧ L.onLine q := by
  sorry

end Valtr

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Hull

@[expose] public section
noncomputable section
namespace EvenHulls
open Real MeasureTheory

abbrev Point := ℝ × ℝ

def unit (t : ℝ) : Point := (cos t, sin t)
def alpha (m : ℕ) : ℝ := π / (2 * (m : ℝ))
def radius (m : ℕ) : ℝ := 1 / (2 * cos (alpha m))
def cellArea (m : ℕ) : ℝ := m * tan (alpha m) / 2
def base (m : ℕ) : ℝ := if m % 2 = 1 then radius m else 1 / 2

def vertex (m : ℕ) (r : ℝ) (p : Point) (t : ℝ) (j : ℕ) : Point :=
  p + r • unit (t + j * (π / m))

def cell (m : ℕ) (r : ℝ) (p : Point) (t : ℝ) : Set Point :=
  convexHull ℝ (vertex m r p t '' Set.Iio (2*m))

def side (m : ℕ) (r : ℝ) (p : Point) (t : ℝ) (j : ℕ) : Set Point :=
  {vertex m r p t j, vertex m r p t ((j+1) % (2*m))}

def packing {n : ℕ} (m : ℕ) (r : ℝ) (p : Fin n → Point) (t : Fin n → ℝ) : Prop :=
  0 < r ∧
  (∀ i j, i ≠ j → Disjoint (interior (cell m r (p i) (t i)))
    (interior (cell m r (p j) (t j)))) ∧
  ∀ i j, Relation.ReflTransGen (fun a b : Fin n =>
    ∃ u < 2*m, ∃ v < 2*m, side m r (p a) (t a) u = side m r (p b) (t b) v) i j

def values (m n : ℕ) : Set ℝ :=
  {x | ∃ (r : ℝ) (p : Fin n → Point) (t : Fin n → ℝ) (i : Fin n),
    packing m r p t ∧
    x = volume.real (convexHull ℝ (⋃ j, cell m r (p j) (t j))) /
      volume.real (cell m r (p i) (t i))}

def score (m : ℕ) (c : Fin m → ℕ) : ℝ :=
  (∑ i, ∑ j, (c i : ℝ) * c j * |sin (((j.val : ℝ) - i.val) * (π / m))|) / 4 +
  ∑ i, (c i : ℝ) * radius m * sin ((2 * (i.val : ℝ) + 1) * alpha m)

def scores (m s : ℕ) : Set ℝ :=
  {x | ∃ c : Fin m → ℕ, (∑ i, c i) = s ∧ x = score m c}

/-- The exact maximum in units of one cell for n regular (2m)-gons. -/
theorem maximum (m n : ℕ) (hm : 4 ≤ m) (hn : 1 ≤ n) :
    ∃ q : ℝ, IsGreatest (scores m (n-1)) q ∧
      IsGreatest (values m n) (1 + (base m * (n-1 : ℕ) + q) / cellArea m) := by
  sorry

end EvenHulls

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Hull

/-! The final statement: largest hull area of `n` edge-connected congruent regular `k`-gons, `k ≥ 5` odd.
Same form as the even theorem in `EvenHulls`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls
open Real MeasureTheory

abbrev Point := ℝ × ℝ

def unit (x : ℝ) : Point := (cos x, sin x)

/-! ### Packings. Scale, positions and angles are free. -/

/-- Vertex `j` of the regular `k`-gon with centre `p`, circumradius `r` and first vertex at angle `a`. -/
def vertex (k : ℕ) (r : ℝ) (p : Point) (a : ℝ) (j : ℕ) : Point := p + r • unit (a + j * (2 * π / k))

def cell (k : ℕ) (r : ℝ) (p : Point) (a : ℝ) : Set Point := convexHull ℝ (vertex k r p a '' Set.Iio k)

/-- A side, given by its two end points. -/
def side (k : ℕ) (r : ℝ) (p : Point) (a : ℝ) (j : ℕ) : Set Point :=
  {vertex k r p a j, vertex k r p a ((j + 1) % k)}

/-- Disjoint interiors, and any two cells are linked by a chain of cells with a common side. -/
def packing {n : ℕ} (k : ℕ) (r : ℝ) (p : Fin n → Point) (a : Fin n → ℝ) : Prop :=
  0 < r ∧
  (∀ i j, i ≠ j → Disjoint (interior (cell k r (p i) (a i))) (interior (cell k r (p j) (a j)))) ∧
  ∀ i j, Relation.ReflTransGen (fun i j : Fin n =>
    ∃ u < k, ∃ v < k, side k r (p i) (a i) u = side k r (p j) (a j) v) i j

/-- Hull areas of packings of `n` cells, in units of one cell. -/
def values (k n : ℕ) : Set ℝ :=
  {x | ∃ (r : ℝ) (p : Fin n → Point) (a : Fin n → ℝ) (i : Fin n), packing k r p a ∧
    x = volume.real (convexHull ℝ (⋃ j, cell k r (p j) (a j))) / volume.real (cell k r (p i) (a i))}

/-! ### Words. Only the letters `h 0, …, h (m-1)` of a word of `m` steps are used. -/

/-- Circumradius of a `k`-gon with apothem one half. Neighbours then have centres at distance 1. -/
def radius (k : ℕ) : ℝ := 1 / (2 * cos (π / k))

/-- Centre of cell `i`: start at the origin and make the steps of angle `h_0 π/k, …, h_{i-1} π/k`. -/
def centre (k : ℕ) (h : ℕ → ℤ) (i : ℕ) : Point := ∑ j ∈ Finset.range i, unit (h j * (π / k))

/-- Cell `i` of a word. Its vertices have angles `j π/k` with `j ≡ i + 1` mod 2. -/
def wordCell (k : ℕ) (h : ℕ → ℤ) (i : ℕ) : Set Point :=
  cell k (radius k) (centre k h i) ((i + 1) * (π / k))

/-- Letters of alternating parity in `[-1, k]`, the first is 0, and no letter exceeds a later one by more
than 1. There are finitely many such words of `m` letters. -/
def Ordered (k m : ℕ) (h : ℕ → ℤ) : Prop :=
  (0 < m → h 0 = 0) ∧ (∀ i < m, (h i - i) % 2 = 0 ∧ -1 ≤ h i ∧ h i ≤ k) ∧
  ∀ i j, i < j → j < m → h i ≤ h j + 1

/-- The cells `0, …, m` of the word have pairwise disjoint interiors. -/
def Clear (k m : ℕ) (h : ℕ → ℤ) : Prop :=
  ∀ i j, i < j → j ≤ m → Disjoint (interior (wordCell k h i)) (interior (wordCell k h j))

def wordHull (k m : ℕ) (h : ℕ → ℤ) : Set Point := convexHull ℝ (⋃ i : Fin (m + 1), wordCell k h i)

/-- Hull areas of the `m + 1` cells of ordered words without overlaps, in units of one cell. -/
def wordValues (k m : ℕ) : Set ℝ :=
  {x | ∃ h, Ordered k m h ∧ Clear k m h ∧ x = volume.real (wordHull k m h) / volume.real (wordCell k h 0)}

/-- **Final theorem.** The largest hull area over all packings of `n` cells exists and is the largest one
over the finitely many ordered words of `n - 1` steps without overlaps. -/
def Maximum : Prop := ∀ k n : ℕ, 5 ≤ k → Odd k → 1 ≤ n →
  ∃ q : ℝ, IsGreatest (wordValues k (n - 1)) q ∧ IsGreatest (values k n) q

end OddHulls

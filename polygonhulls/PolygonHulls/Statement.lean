module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Hull

/-! Largest hull area of `n` edge-connected congruent regular `k`-gons, for every `k ≥ 5` except `k = 6`.
These are all definitions that the theorems in `Solution.lean` need. They use only mathlib. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PolygonHulls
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

/-! ### Words

A word of `m` steps describes a chain of `m + 1` cells. Each cell is the one before, turned by `π` about the midpoint
of the common side. Only the letters `h 0, …, h (m-1)` are used. -/

/-- Circumradius of a `k`-gon with apothem one half. Neighbours then have centres at distance 1. -/
def radius (k : ℕ) : ℝ := 1 / (2 * cos (π / k))

/-- Centre of cell `i`: start at the origin and make the steps of angle `h_0 π/k, …, h_{i-1} π/k`. -/
def centre (k : ℕ) (h : ℕ → ℤ) (i : ℕ) : Point := ∑ j ∈ Finset.range i, unit (h j * (π / k))

/-- Cell `i` of a word: `i` half turns after cell `0`, whose first vertex has angle `π/k`. Its outer side normals have
the angles `j π/k` with `j ≡ i k` mod 2. -/
def wordCell (k : ℕ) (h : ℕ → ℤ) (i : ℕ) : Set Point :=
  cell k (radius k) (centre k h i) (π / k + i * π)

/-- Step `i` crosses a side of cell `i`, that is `h i ≡ i k` mod 2: all letters are even for even `k`, and they alternate
for odd `k`. The first letter is 0, all letters lie in `[-1, k]`, and no letter exceeds a later one by more than 1. For
even `k` the letters are therefore weakly increasing. There are finitely many such words of `m` letters. -/
def Ordered (k m : ℕ) (h : ℕ → ℤ) : Prop :=
  (0 < m → h 0 = 0) ∧ (∀ i < m, (h i - i * k) % 2 = 0 ∧ -1 ≤ h i ∧ h i ≤ k) ∧
  ∀ i j, i < j → j < m → h i ≤ h j + 1

/-- The cells `0, …, m` of the word have pairwise disjoint interiors. -/
def Clear (k m : ℕ) (h : ℕ → ℤ) : Prop :=
  ∀ i j, i < j → j ≤ m → Disjoint (interior (wordCell k h i)) (interior (wordCell k h j))

def wordHull (k m : ℕ) (h : ℕ → ℤ) : Set Point := convexHull ℝ (⋃ i : Fin (m + 1), wordCell k h i)

/-- Hull areas of the `m + 1` cells of ordered words without overlaps, in units of one cell. -/
def wordValues (k m : ℕ) : Set ℝ :=
  {x | ∃ h, Ordered k m h ∧ Clear k m h ∧ x = volume.real (wordHull k m h) / volume.real (wordCell k h 0)}

/-! ### Even `k = 2 m`: the maximum as a function of step counts

`c i` is the number of steps of angle `i π/m`. -/

/-- Area of a cell of apothem one half. -/
def cellArea (k : ℕ) : ℝ := k * tan (π / k) / 4

/-- Half the extent of a cell perpendicular to a step: the circumradius if `m` is odd, the apothem if `m` is even. -/
def halfWidth (m : ℕ) : ℝ := if m % 2 = 1 then radius (2 * m) else 1 / 2

def score (m : ℕ) (c : Fin m → ℕ) : ℝ :=
  (∑ i, ∑ j, (c i : ℝ) * c j * |sin (((j.val : ℝ) - i.val) * (π / m))|) / 4 +
  ∑ i, (c i : ℝ) * radius (2 * m) * sin ((2 * (i.val : ℝ) + 1) * (π / (2 * m)))

def scores (m s : ℕ) : Set ℝ := {x | ∃ c : Fin m → ℕ, ∑ i, c i = s ∧ x = score m c}

/-! ### Odd `k`: the explicit form of the maximum, and its leading coefficient -/

/-- A sorted word of `m` steps for odd `k` with candidate base indices `a,b`. For positive `m` these select vertices
on the first and last cells. All letters lie in `[a - k - 1, b + 1]`. The definition does not require the chosen
vertices to be hull corners or the cell interiors to be disjoint. -/
structure Based (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ) : Prop where
  word : ∀ i < m, (h i - i) % 2 = 0
  sorted : ∀ i j, i < j → j < m → h i ≤ h j + 1
  first : (a - h 0) % 2 = 1
  last : (b - h (m - 1)) % 2 = 0
  base : |a - b| ≤ 2
  legal : ∀ i < m, a ≤ h i + k + 1 ∧ h i - 1 ≤ b

/-- Score of a sorted word with base `(a, b)`, for odd `k`: the doubled area of its cell polygon, counted with sign. Its
terms are the cell, one term for each pair of steps, `C` for each step, `D` for each descent `h (i+1) = h i - 1`, and the
terms of the base. The theorem `odd_maximum` says that the largest score is the doubled area of the largest hull. -/
def pathScore (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ) : ℝ :=
  let t := π / k; let r := radius k; let δ := r ^ 2 * sin t * (1 - cos t)
  let C := if k % 4 = 1 then 2 * r * cos (t / 2) + δ else 2 * r * cos (t / 2) - δ
  let D := if k % 4 = 1 then sin t - 2 * δ else sin t * (1 - 2 * sin (t / 2) / cos t) + 2 * δ
  2 * cellArea k + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, sin ((h j - h i) * t) + m * C +
    ((Finset.range (m - 1)).filter fun i => h (i + 1) = h i - 1).card * D +
    r * ∑ i ∈ Finset.range m, (sin ((a - h i) * t) + sin ((b - h i) * t)) +
    r ^ 2 * (sin ((a - b) * t) - (a - b) / 2 * sin (2 * t))

def pathScores (k m : ℕ) : Set ℝ := {x | ∃ h a b, Based k m h a b ∧ x = pathScore k m h a b}

/-- `cos³(π/2k) / (k² sin(π/2k) tan(π/k))`. -/
def leading (k : ℕ) : ℝ := cos (π / k / 2) ^ 3 / (k ^ 2 * sin (π / k / 2) * tan (π / k))

end PolygonHulls

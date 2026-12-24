module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.Hull

/-! Definitions and target statements for one-sided chains.
The targets are propositions, proved in `Chains.Main`. -/

@[expose] public section

noncomputable section
namespace Chains
open Real

/-! ### Plane -/

abbrev Point := ℝ × ℝ

def det (a b : Point) : ℝ := a.1 * b.2 - a.2 * b.1

/-- Positive if `a, b, c` turn left. -/
def turn (a b c : Point) : ℝ := det (b - a) (c - a)

/-- Rotation by +90°. -/
def J (a : Point) : Point := (-a.2, a.1)

def unit (x : ℝ) : Point := (cos x, sin x)

def chain : List Point → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => det a b + chain (b :: l)

/-- Doubled signed area of a closed polygon (shoelace sum). -/
def area2 : List Point → ℝ
  | [] => 0
  | a :: l => chain (a :: l ++ [a])

/-- The edge from `a` to `b` of a counterclockwise polygon has outer normal of angle `x`. -/
def Normal (a b : Point) (x : ℝ) : Prop := ∃ ρ : ℝ, 0 < ρ ∧ b - a = ρ • J (unit x)

/-! ### Chains of cells -/

/-- The angle `t = π / k`. -/
def ang (k : ℕ) : ℝ := π / k

/-- Circumradius of a cell of apothem one half. -/
def rad (k : ℕ) : ℝ := 1 / (2 * cos (ang k))

/-- `P_v`: start at the origin and make the steps `e(h_i t)`, `i < v`. Letters `h i` with `i ≥ m` are never used. -/
def centre (k : ℕ) (h : ℕ → ℤ) (v : ℕ) : Point := ∑ i ∈ Finset.range v, unit (h i * ang k)

/-- A cell number and a vertex index. -/
abbrev Label := ℕ × ℤ

/-- The point `P_v + r e(j t)`. -/
def pos (k : ℕ) (h : ℕ → ℤ) (c : Label) : Point := centre k h c.1 + rad k • unit (c.2 * ang k)

/-- The label names a vertex of its cell: vertex indices of cell `v` have the parity of `v + 1`. -/
def Corner (c : Label) : Prop := (c.2 - c.1) % 2 = 1

/-- Cell `v` as a set. -/
def cell (k : ℕ) (h : ℕ → ℤ) (v : ℕ) : Set Point :=
  convexHull ℝ {p | ∃ j : ℤ, Corner (v, j) ∧ p = pos k h (v, j)}

/-- A word of `m` steps, `h i ≡ i` mod 2. -/
def Word (m : ℕ) (h : ℕ → ℤ) : Prop := ∀ i < m, (h i - i) % 2 = 0

/-- The class `𝒫_m`: a word and a strictly convex counterclockwise polygon with at least three corners,
each a vertex of one of the cells `0, …, m`, with weakly increasing cell numbers. Cells may overlap. -/
structure Polygon (k m : ℕ) (h : ℕ → ℤ) (L : List Label) : Prop where
  word : Word m h
  corner : ∀ c ∈ L, c.1 ≤ m ∧ Corner c
  mono : L.Pairwise (fun a b => a.1 ≤ b.1)
  three : 3 ≤ L.length
  convex : ∀ a b c, [a, b, c].Sublist L → 0 < turn (pos k h a) (pos k h b) (pos k h c)

/-- Doubled area of the polygon. -/
def value (k : ℕ) (h : ℕ → ℤ) (L : List Label) : ℝ := area2 (L.map (pos k h))

/-- A maximizer of `𝒫_m`. -/
structure Best (k m : ℕ) (h : ℕ → ℤ) (L : List Label) : Prop where
  mem : Polygon k m h L
  max : ∀ h' L', Polygon k m h' L' → value k h' L' ≤ value k h L

/-- An edge other than the base. The base goes from the last corner to the first. -/
def Edge (L : List Label) (u v : Label) : Prop := [u, v] <:+: L

/-- An edge between different cells. -/
def Hop (L : List Label) (u v : Label) : Prop := Edge L u v ∧ u.1 < v.1

/-- Step `i` leads from the part of the chain up to `u` to the part from `v` on. -/
def Crosses (i : ℕ) (u v : Label) : Prop := u.1 ≤ i ∧ i < v.1

def Base (L : List Label) (p q : Label) : Prop := L.head? = some p ∧ L.getLast? = some q

/-- `J (μ - μ₀)`, `μ` the midpoint of `u v` and `μ₀` the midpoint of the base. -/
def lever (u v p q : Point) : Point := J ((1/2 : ℝ) • (u + v) - (1/2 : ℝ) • (p + q))

/-- The lever conditions for a word with suitably lifted letters. -/
structure Levers (k m : ℕ) (h : ℕ → ℤ) (L : List Label) (φ : ℕ → ℝ) : Prop where
  mono : ∀ i j, i ≤ j → j < m → φ i ≤ φ j
  span : ∀ i j, i < m → j < m → φ j < φ i + π
  same : ∀ i j, i < m → j < m → (φ i = φ j ↔ ∃ u v, Hop L u v ∧ Crosses i u v ∧ Crosses j u v)
  near : ∀ i < m, |h i * ang k - φ i| ≤ ang k
  direction : ∀ i < m, ∀ u v p q, Hop L u v → Crosses i u v → Base L p q →
    ∃ ρ : ℝ, 0 < ρ ∧ lever (pos k h u) (pos k h v) (pos k h p) (pos k h q) = ρ • unit (φ i)

/-- The hop is a single letter, or a run `(j+1, j)^q`, with the stated outer normal. -/
def Shape (k : ℕ) (h : ℕ → ℤ) (u v : Label) : Prop :=
  (v.1 = u.1 + 1 ∧ Normal (pos k h u) (pos k h v) ((h u.1 - k/2) * ang k)) ∨
  ∃ (j : ℤ) (q : ℕ), 1 ≤ q ∧ v.1 = u.1 + 2 * q ∧
    (∀ s < q, h (u.1 + 2 * s) = j + 1 ∧ h (u.1 + 2 * s + 1) = j) ∧
    Normal (pos k h u) (pos k h v) ((j + 1/2 - k/2) * ang k)

/-! ### Targets -/
namespace Target

def existence : Prop := ∀ k m : ℕ, 5 ≤ k → ∃ h L, Best k m h L

/-- The base joins the first and the last cell. -/
def ends : Prop := ∀ (k m : ℕ) h L, 5 ≤ k → Odd k → Best k m h L →
  ∀ p q, Base L p q → p.1 = 0 ∧ q.1 = m

/-- Lifted letters with increasing levers. The lifted word has the same cells and is again a maximizer. -/
def levers : Prop := ∀ (k m : ℕ) h L, 5 ≤ k → Odd k → Best k m h L →
  ∃ g φ, (∀ i < m, g i ≡ h i [ZMOD 2 * k]) ∧ (∀ c ∈ L, pos k g c = pos k h c) ∧
    Best k m g L ∧ Levers k m g L φ

/-- No cell between the ends of an edge protrudes beyond it. -/
def protrusion : Prop := ∀ (k m : ℕ) h L, 5 ≤ k → Best k m h L →
  (∀ u v, Edge L u v → ∀ w, u.1 ≤ w → w ≤ v.1 → ∀ x ∈ cell k h w,
    0 ≤ turn (pos k h u) (pos k h v) x) ∧
  ∀ p q, Base L p q → ∀ w, w = 0 ∨ w = m → ∀ x ∈ cell k h w,
    0 ≤ turn (pos k h q) (pos k h p) x

/-- Hop shapes with their normals, and the order of the letters. -/
def hops : Prop := ∀ (k m : ℕ) h L φ, 5 ≤ k → Odd k → Best k m h L → Levers k m h L φ →
  (∀ u v, Hop L u v → Shape k h u v) ∧ ∀ i j, i < j → j < m → h i ≤ h j + 1

end Target
end Chains

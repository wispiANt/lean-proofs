module

public import OddHulls.Statement
public import Chains.Statement
public import EvenHulls.CloneGap
public import EvenHulls.CutsFan
public import Kernel.StarCheck
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! The intermediate statements of the odd proof, as propositions `Target.… `. This file only defines them, the proofs are in
`A`, `B`, `C` and `D`. Notation: `t = ang k = π/k`, `c = cos (t/2)`, `s = sin (t/2)`, `r = rad k = 1/(2 cos t)`,
`e(x) = unit x`. Areas in the targets are doubled. Cells are numbered by `Fin (m+1)`, so `n = m + 1`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls
open Real MeasureTheory Relation
open Chains (ang rad)
open EvenHulls (det dot gapAtom gapCross)

/-! ### Constants -/

def co (k : ℕ) : ℝ := cos (ang k / 2)
def si (k : ℕ) : ℝ := sin (ang k / 2)
/-- `α = cot (t/2) / (2k)`. -/
def alpha (k : ℕ) : ℝ := co k / si k / (2 * k)
/-- Doubled area `K₀` of a cell. -/
def cell2 (k : ℕ) : ℝ := k / 2 * tan (ang k)
/-- Mass `(1-s)/(2c)` of a half edge at a leaf. -/
def leafMass (k : ℕ) : ℝ := (1 - si k) / (2 * co k)

/-! ### Animals in the common frame

Cell `i` has centre `P i` and type `σ i` (only its parity matters): side normals `e(j t)` with `j ≡ σ i`,
corners `P i + r e(j t)` with `j ≡ σ i + 1` mod 2. -/

def tile (k : ℕ) (p : Point) (z : ℤ) : Set Point :=
  convexHull ℝ {q | ∃ j : ℤ, (j - z) % 2 = 1 ∧ q = p + rad k • unit (j * ang k)}

/-- Cell `j` is the neighbour of cell `i` across the side of `i` with normal `e(h t)`. -/
def Step (k : ℕ) {n : ℕ} (P : Fin n → Point) (σ : Fin n → ℤ) (i : Fin n) (h : ℤ) (j : Fin n) : Prop :=
  (h - σ i) % 2 = 0 ∧ (σ j - σ i) % 2 = 1 ∧ P j = P i + unit (h * ang k)

structure Animal (k : ℕ) {n : ℕ} (P : Fin n → Point) (σ : Fin n → ℤ) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (tile k (P i) (σ i))) (interior (tile k (P j) (σ j)))
  linked : ∀ i j, ReflTransGen (fun i j => ∃ h : ℤ, Step k P σ i h j) i j

def hull (k : ℕ) {n : ℕ} (P : Fin n → Point) (σ : Fin n → ℤ) : Set Point :=
  convexHull ℝ (⋃ i, tile k (P i) (σ i))

/-- Doubled hull area. -/
def hull2 (k : ℕ) {n : ℕ} (P : Fin n → Point) (σ : Fin n → ℤ) : ℝ := 2 * volume.real (hull k P σ)

/-! ### Spanning trees -/

section Tree
variable {m : ℕ} (u v : Fin m → Fin (m + 1)) (h : Fin m → ℤ)

/-- A spanning tree of the graph of shared sides: `m` edges, edge `e` from `u e` to `v e` in direction `h e`. -/
structure Tree (k : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) : Prop where
  step : ∀ e, Step k P σ (u e) (h e) (v e)
  linked : ∀ i j, ReflTransGen (fun i j => ∃ e : Fin m, (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) i j

/-- Cell `i` stays connected to `v e` if edge `e` is removed. -/
def Far (e : Fin m) (i : Fin (m + 1)) : Prop :=
  ReflTransGen (fun i j => ∃ f : Fin m, f ≠ e ∧ ((u f = i ∧ v f = j) ∨ (u f = j ∧ v f = i))) (v e) i

/-- Directions of the tree edges at cell `i`, seen from `i`. Its size is the degree of `i` in the tree. -/
def out (k : ℕ) (i : Fin (m + 1)) : Finset (ZMod (2 * k)) :=
  (Finset.univ.filter fun e => u e = i).image (fun e => ((h e : ℤ) : ZMod (2 * k))) ∪
  (Finset.univ.filter fun e => v e = i).image (fun e => ((h e + k : ℤ) : ZMod (2 * k)))

end Tree

/-! ### Hull corners and labels -/

def corner (k : ℕ) {n : ℕ} (P : Fin n → Point) (x : ℕ → Fin n) (p : ℕ → ℤ) (g : ℕ) : Point :=
  P (x g) + rad k • unit (p g * ang k)

/-- The strict corners `0, …, M-1` of the hull, counterclockwise. Corner `g` is vertex `p g` of cell `x g` and
of no other cell. Gap `g` is the hull side from corner `g` to corner `g+1`. -/
structure Corners (k : ℕ) {n : ℕ} (P : Fin n → Point) (σ : Fin n → ℤ)
    (M : ℕ) (x : ℕ → Fin n) (p : ℕ → ℤ) : Prop where
  three : 3 ≤ M
  closed : x M = x 0 ∧ p M = p 0
  index : ∀ g ≤ M, (p g - σ (x g)) % 2 = 1
  convex : EvenHulls.Fan.Positive (corner k P x p) M
  hull : convexHull ℝ (corner k P x p '' Set.Iio M) = hull k P σ
  owner : ∀ g < M, ∀ i, corner k P x p g ∈ tile k (P i) (σ i) → i = x g

/-- The order `o` runs through all cells along shared sides, and some hull side leads from a corner of its last
cell to a corner of its first cell. Other shared sides are allowed, so this includes some cycles. -/
def OneSided (k : ℕ) {m : ℕ} (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) : Prop :=
  ∃ (o : Equiv.Perm (Fin (m + 1))) (M : ℕ) (x : ℕ → Fin (m + 1)) (p : ℕ → ℤ) (g : ℕ),
    (∀ i : Fin m, ∃ h : ℤ, Step k P σ (o i.castSucc) h (o i.succ)) ∧
    Corners k P σ M x p ∧ g < M ∧ x g = o (Fin.last m) ∧ x (g + 1) = o 0

/-- Edge `e` has the label `{a e, b e}`, or none if `a e = b e`. -/
def Uses {m : ℕ} (a b : Fin m → ℕ) (e : Fin m) (g : ℕ) : Prop := a e ≠ b e ∧ (g = a e ∨ g = b e)

/-- Labels are pairs of gaps and do not cross. The form of `EvenHulls.gap_clone`. -/
structure Labels {m : ℕ} (M : ℕ) (a b : Fin m → ℕ) : Prop where
  order : ∀ e, a e ≤ b e ∧ b e < M
  cross : ∀ e f, a e ≠ a f → a e ≠ b f → b e ≠ a f → b e ≠ b f →
    (a e < a f ∧ a f < b e ↔ a e < b f ∧ b f < b e)

/-- The gaps have two colours and every label joins both. True if the tree is a path. -/
def Bipartite {m : ℕ} (a b : Fin m → ℕ) : Prop :=
  ∃ up : ℕ → Prop, ∀ e, a e ≠ b e → (up (a e) ↔ ¬ up (b e))

/-- Vector of gap `g` if edge `e` carries the vector `w e`. -/
def total {m : ℕ} (a b : Fin m → ℕ) (w : Fin m → Point) (g : ℕ) : Point :=
  ∑ e, gapAtom (a e) (b e) (w e) g

/-- The walk around the hull, with labels for the edges of a spanning tree. `sum` holds for arbitrary nodes `y`. -/
structure Walk (k : ℕ) {m : ℕ} (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) (u v : Fin m → Fin (m + 1))
    (M : ℕ) (x : ℕ → Fin (m + 1)) (p : ℕ → ℤ) (a b : Fin m → ℕ) (ε : Fin m → ℝ) : Prop where
  corners : Corners k P σ M x p
  labels : Labels M a b
  cut : ∀ e, ∀ g ≤ M, (Far u v e (x g) ↔ (Far u v e (x 0) ↔ ¬ (a e < g ∧ g ≤ b e)))
  sign : ∀ e, (Far u v e (x 0) → ε e = -1) ∧ (¬ Far u v e (x 0) → ε e = 1)
  sum : ∀ y : Fin (m + 1) → Point, ∀ g < M,
    y (x (g + 1)) - y (x g) = total a b (fun e => ε e • (y (v e) - y (u e))) g

/-! ### Area bounds -/

/-- Euclidean length. (The norm of `ℝ × ℝ` in mathlib is the maximum norm.) -/
def len (z : Point) : ℝ := √(z.1 ^ 2 + z.2 ^ 2)

/-- `Σ N(g_i) + Σ_{i<j} det(g_i, g_j)`, the doubled form of `EvenHulls.gapObjective`. -/
def phi (M : ℕ) (N : Point → ℝ) (g : ℕ → Point) : ℝ := ∑ i ∈ Finset.range M, N (g i) + gapCross M g g

/-- The contact norm `N*`: weight `A₁ = 2r` on half-integer directions, `N₁` on integer ones. -/
def contactOne (k : ℕ) : ℝ := 2 * rad k * co k + rad k ^ 2 * sin (ang k) * (1 - cos (ang k))
def contactNorm (k : ℕ) (z : Point) : ℝ :=
  ⨆ j : Fin (4 * k), (if j.val % 2 = 1 then 2 * rad k else contactOne k) * dot z (unit (j.val * (ang k / 2)))

/-- `N*` for two cells of the same type `z`: only corner directions of this type, `j ≡ z + 1` mod 2. -/
def contactSame (k : ℕ) (z : ℤ) (w : Point) : ℝ :=
  ⨆ j : Fin k, 2 * rad k * det (unit (((z + 1 + 2 * (j.val : ℤ) : ℤ) : ℝ) * ang k)) w

/-- Node of a cell: its centre, or moved by `δ` in an integer direction. -/
def GridNode (k : ℕ) (δ : ℝ) (p y : Point) : Prop := y = p ∨ ∃ b : ℤ, y = p + δ • unit (b * ang k)

/-- Constant of the disc bound with such nodes, at most `2π(r+δ)²`. The pentagon estimates use it at `k = 5`. -/
def discConst (k : ℕ) (δ : ℝ) : ℝ :=
  2 * k * sin (ang k) * (rad k ^ 2 + δ ^ 2) + 8 * k * si k * rad k * δ

/-! ### Masses -/

/-- `z` lies in `w` times the regular `2k`-gon with corners `e((j+κ)t)`. For `κ = 1/2` this is `wΠ`, for `κ = 0`
it is the hull of the lattice directions. -/
def InPoly (k : ℕ) (κ w : ℝ) (z : Point) : Prop := ∀ j : ℤ, dot z (unit ((j + κ + 1 / 2) * ang k)) ≤ co k * w

section Nodes
variable {m : ℕ} (P : Fin (m + 1) → Point) (u v : Fin m → Fin (m + 1)) (h : Fin m → ℤ)
  (y : Fin (m + 1) → Point) (μ : Fin m → Fin (m + 1) → ℝ)

/-- The half edge from the node of `i` to the midpoint of the side of edge `e`. -/
def halfEdge (e : Fin m) (i : Fin (m + 1)) : Point := (1 / 2 : ℝ) • (P (u e) + P (v e)) - y i

def mass (e : Fin m) : ℝ := μ e (u e) + μ e (v e)

/-- Nodes `y`, moved by `s/2`, and masses `μ e i` of the half edges, for `i` an end of `e`. -/
structure Nodes (k : ℕ) : Prop where
  grid : ∀ i, GridNode k (si k / 2) (P i) (y i)
  half : ∀ e i, u e = i ∨ v e = i → InPoly k (1 / 2) (μ e i) (halfEdge P u v y e i) ∧ leafMass k ≤ μ e i
  leaf : ∀ (i : Fin (m + 1)) (d : ℤ), out u v h k i = {(d : ZMod (2 * k))} →
    y i = P i + (si k / 2) • unit (d * ang k) ∧ ∀ e, u e = i ∨ v e = i → μ e i = leafMass k
  two : ∀ i, (out u v h k i).card = 2 → ∀ e, u e = i ∨ v e = i → μ e i = co k / 2

end Nodes

/-! ### Star and triangle -/

def Gauge (N : Point → ℝ) : Prop :=
  (∀ x y, N (x + y) ≤ N x + N y) ∧ ∀ (z : ℝ) (x : Point), N (z • x) = |z| * N x

/-- Determinant and change of length when `f` meets a hub group of mass `a` in direction `d`. -/
def corr (N : Point → ℝ) (a : ℝ) (d f : Point) : ℝ :=
  |det (a • d) f| + max (N (a • d + f)) (N (a • d - f)) - a * N d

def ray (k : ℕ) (κ : ℝ) (j : ℤ) : Point := unit ((j + κ) * ang k)

/-- `X` is at most `extra` plus a star: hub masses `W l` on the `k` lines with sum `q`, and one vector `f` off the
hub, which meets a group of mass `a` on line `i` and one of mass `b` on line `j` (only the first if `one`). All masses
lie in `G`: `⊤` for real masses, `AddSubgroup.zmultiples 1` for whole edges. -/
def Star (k : ℕ) (κ : ℝ) (N : Point → ℝ) (G : AddSubgroup ℝ) (q extra : ℝ) (f : Point) (one : Prop) (X : ℝ) : Prop :=
  ∃ (W z : Fin k → ℝ) (i j : Fin k) (a b : ℝ), (∀ l, W l ∈ G) ∧ a ∈ G ∧ b ∈ G ∧
    (∀ l, |z l| ≤ W l) ∧ ∑ l, W l = q ∧ 0 ≤ a ∧ 0 ≤ b ∧
    (one → b = 0) ∧ a ≤ W i ∧ b ≤ W j ∧ (i = j → a + b ≤ W i) ∧
    X ≤ extra + (∑ l, ∑ l', W l * W l' * |sin (((l.val : ℝ) - l'.val) * ang k)|) / 2 +
      N (∑ l, z l • ray k κ l.val) + ∑ l, W l * N (ray k κ l.val) +
      corr N a (ray k κ i.val) f + corr N b (ray k κ j.val) f

/-- `X` is at most the value of a triangle of total mass `W`. -/
def Triangle (k : ℕ) (κ : ℝ) (N : Point → ℝ) (G : AddSubgroup ℝ) (W X : ℝ) : Prop :=
  ∃ (a b c : ℝ) (i j l : ℤ), a ∈ G ∧ b ∈ G ∧ c ∈ G ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = W ∧
    let x := a • ray k κ i; let y := b • ray k κ j; let z := c • ray k κ l
    X ≤ |det (x - y) (y - z)| + N (x - y) + N (y - z) + N (z - x)

/-! ### Lower bounds by words -/

/-- Some polygon of `𝒫_m` has doubled area at least `X`. -/
def Reaches (k m : ℕ) (X : ℝ) : Prop := ∃ h L, Chains.Polygon k m h L ∧ X ≤ Chains.value k h L

/-- `V(h; a, b)`: doubled area of the path polygon of a sorted word `h` with base `(a, b)`. -/
def pathValue (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ) : ℝ :=
  let t := ang k; let r := rad k; let δ := r ^ 2 * sin t * (1 - cos t)
  let C := if k % 4 = 1 then 2 * r * co k + δ else 2 * r * co k - δ
  let Ξ := if k % 4 = 1 then sin t - 2 * δ else sin t * (1 - 2 * si k / cos t) + 2 * δ
  cell2 k + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, sin ((h j - h i) * t) + m * C +
    ((Finset.range (m - 1)).filter fun i => h (i + 1) = h i - 1).card * Ξ +
    r * ∑ i ∈ Finset.range m, (sin ((a - h i) * t) + sin ((b - h i) * t)) +
    r ^ 2 * (sin ((a - b) * t) - (a - b) / 2 * sin (2 * t))

/-- The interpolant `L_d`: linear interpolation of the sine between the multiples `p t`, `p ≡ d` mod 2. -/
def interp (k d : ℕ) (x : ℝ) : ℝ :=
  let t := ang k; let p : ℤ := d + 2 * ⌊(x / t - d) / 2⌋
  sin (p * t) + (x - p * t) / (2 * t) * (sin ((p + 2) * t) - sin (p * t))

/-- Lower bound from rounded directions, `n = m + 1`. -/
def lowerRounded (k m : ℕ) : ℝ :=
  let D := π / (m + 1)
  k * tan (ang k / 2) + m / co k + sin (ang k) / ang k * (cos (D / 2) / sin (D / 2)) +
    ∑ d ∈ Finset.Ico 1 m, ((m : ℝ) - d) * interp k d (d * D)

/-- Lower bound uniform in `k`, `n = m + 1`. -/
def lowerUniform (t : ℝ) (m : ℕ) : ℝ :=
  let n : ℝ := m + 1; let R := cos (π / (2 * n)) / sin (π / (2 * n))
  π / 2 + m + (1 - t ^ 2 / 6) * R + (1 - t ^ 2 / 2) * (n / 2 - 1) * R - 65 / 1000 * t ^ 3 * m * (m - 1)

/-- Lower bound from words with descending pairs, for `q` pairs, `f = 1` or `2`, and `J = k + f - 2`. -/
def lowerBlock (k f q : ℕ) : ℝ :=
  let c := co k; let s := si k
  k * tan (ang k / 2) + (k / 2 + f) * c / s + 2 * c * q / s + 2 * f * c * q / (k * s) +
    4 * c ^ 2 * alpha k * q ^ 2 -
    (if q = 0 then 0 else 4 * c ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k)))) +
    (k + f - 1) / c + 2 * c * q

/-- `T(n) = a sin(π/5) + b sin(2π/5)`, the value of the pentagon words, for `n ≥ 3`. -/
def five (n : ℕ) : ℝ :=
  let v : ℤ × ℤ := if n = 3 then (9, 2) else if n = 4 then (10, 5) else if n = 5 then (18, 4) else
    if n = 7 then (25, 10) else StarBound.T2 n
  v.1 * sin (π / 5) + v.2 * sin (2 * π / 5)

/-- Coefficients of `2T(n)` in `sin(π/7), sin(2π/7), sin(3π/7)`, the value of the heptagon words, for `n ≥ 3`. -/
def seven2 (n : ℕ) : ℤ × ℤ × ℤ :=
  if n = 3 then (4, 12, 2) else if n = 4 then (-8, 14, 12) else if n = 5 then (-16, 14, 24) else
  if n = 6 then (-24, 18, 34) else if n = 7 then (-26, 22, 42) else if n = 9 then (-12, 34, 50) else
  let z : ℤ := (n / 14 : ℕ)
  let A : ℤ × ℤ × ℤ := [(-50, 10, 14), (-66, 6, 26), (-50, 12, 20), (-56, 6, 32), (-34, 16, 22), (-56, 10, 44),
    (-30, 22, 34), (-46, 20, 52), (-22, 30, 46), (-32, 32, 60), (-18, 38, 64), (-32, 40, 84), (2, 52, 76),
    (-14, 56, 98)].getD (n % 14) (0, 0, 0)
  let B : ℤ × ℤ × ℤ := [(20, 4, 24), (32, 16, 28), (32, 20, 40), (44, 32, 44), (44, 36, 56), (56, 48, 60),
    (56, 52, 72), (68, 64, 76), (68, 68, 88), (80, 80, 92), (80, 84, 104), (92, 96, 108), (92, 100, 120),
    (104, 112, 124)].getD (n % 14) (0, 0, 0)
  (A.1 + B.1 * z + 42 * z ^ 2, A.2.1 + B.2.1 * z + 56 * z ^ 2, A.2.2 + B.2.2 * z + 56 * z ^ 2)

def seven (n : ℕ) : ℝ :=
  ((seven2 n).1 * sin (π / 7) + (seven2 n).2.1 * sin (2 * π / 7) + (seven2 n).2.2 * sin (3 * π / 7)) / 2

/-! ## Targets -/
namespace Target

/-! ### A: from packings to walks -/

/-- Every packing is similar to an animal in the common frame. -/
def normalize : Prop := ∀ (k n : ℕ) (r : ℝ) (p : Fin n → Point) (a : Fin n → ℝ), 5 ≤ k → Odd k →
  packing k r p a → ∃ (P : Fin n → Point) (σ : Fin n → ℤ), Animal k P σ ∧ ∀ i,
    volume.real (convexHull ℝ (⋃ j, cell k r (p j) (a j))) / volume.real (cell k r (p i) (a i)) =
      volume.real (hull k P σ) / volume.real (tile k 0 0)

/-- Every animal has a spanning tree. -/
def tree : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ), 5 ≤ k → Odd k →
  Animal k P σ → ∃ u v h, Tree u v h k P σ

/-- Hull corners, owners, and noncrossing labels, for every spanning tree. Follows from `corners_exist` and
`labels`, see `Derived.lean`. -/
def walk : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) (u v : Fin m → Fin (m + 1))
  (h : Fin m → ℤ), 5 ≤ k → Odd k → Animal k P σ → Tree u v h k P σ →
  ∃ M x p a b ε, Walk k P σ u v M x p a b ε

/-- Hull corners and their owners. -/
def corners_exist : Prop := ∀ (k n : ℕ) (P : Fin n → Point) (σ : Fin n → ℤ), 5 ≤ k → Odd k → 1 ≤ n →
  Animal k P σ → ∃ M x p, Corners k P σ M x p

/-- Noncrossing labels, for every spanning tree and every numbering of the hull corners. -/
def labels : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) (u v : Fin m → Fin (m + 1))
  (h : Fin m → ℤ) (M : ℕ) (x : ℕ → Fin (m + 1)) (p : ℕ → ℤ), 5 ≤ k → Odd k → Animal k P σ → Tree u v h k P σ →
  Corners k P σ M x p → ∃ a b ε, Walk k P σ u v M x p a b ε

/-- If the animal is not one-sided, every gap misses an edge of every spanning tree. -/
def missing : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) (u v : Fin m → Fin (m + 1))
  (h : Fin m → ℤ) M x p a b ε, 5 ≤ k → Odd k → Animal k P σ → Tree u v h k P σ →
  Walk k P σ u v M x p a b ε → ¬ OneSided k P σ → ∀ g < M, ∃ e, ¬ Uses a b e g

/-- A gap uses an edge if its two end cells lie on different sides of it. If a gap misses only `e₀`, the tree is
a path with one more leaf `j`, attached at `i` by `e₀`. -/
def one_off : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) (u v : Fin m → Fin (m + 1))
  (h : Fin m → ℤ) M x p a b ε, 5 ≤ k → Odd k → Animal k P σ → Tree u v h k P σ → Walk k P σ u v M x p a b ε →
  ∀ g < M, (∀ e, Uses a b e g ↔ ¬ (Far u v e (x g) ↔ Far u v e (x (g + 1)))) ∧
    ∀ e₀, ¬ Uses a b e₀ g → (∀ e, e ≠ e₀ → Uses a b e g) →
      ∃ i j, (u e₀ = i ∧ v e₀ = j ∨ u e₀ = j ∧ v e₀ = i) ∧ (out u v h k j).card = 1 ∧ (out u v h k i).card ≤ 3 ∧
        (∀ l, l ≠ i → (out u v h k l).card ≤ 2) ∧ j ≠ x g ∧ j ≠ x (g + 1) ∧
        ((out u v h k i).card = 3 →
          x g ≠ x (g + 1) ∧ (out u v h k (x g)).card = 1 ∧ (out u v h k (x (g + 1))).card = 1)

/-- Degrees count edges, and their sum is `2m`. -/
def degrees : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) (u v : Fin m → Fin (m + 1))
  (h : Fin m → ℤ), 5 ≤ k → Odd k → Animal k P σ → Tree u v h k P σ → (∀ e, u e ≠ v e) ∧
  (∀ i, (Finset.univ.filter fun e => u e = i ∨ v e = i).card = (out u v h k i).card) ∧
  ∑ i, (out u v h k i).card = 2 * m

/-- If the tree is a path, every label joins an up gap to a down gap. -/
def bipartite : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ)
  (u v : Fin m → Fin (m + 1)) (h : Fin m → ℤ) M x p a b ε, 5 ≤ k → Odd k → Animal k P σ →
  Tree u v h k P σ → Walk k P σ u v M x p a b ε → (∀ i, (out u v h k i).card ≤ 2) → Bipartite a b

/-- Contact bound, nodes at the centres. Weaker than `contact_types`, from which `Derived.lean` proves it. -/
def contact : Prop := ∀ (k n : ℕ) (P : Fin n → Point) (σ : Fin n → ℤ) M x p, 5 ≤ k → Odd k →
  Animal k P σ → Corners k P σ M x p →
  hull2 k P σ ≤ cell2 k + phi M (contactNorm k) (fun g => P (x (g + 1)) - P (x g))

/-- Contact bound, nodes at the centres. Two cells of the same type count only with their own corner directions. -/
def contact_types : Prop := ∀ (k n : ℕ) (P : Fin n → Point) (σ : Fin n → ℤ) (M : ℕ) (x : ℕ → Fin n) (p : ℕ → ℤ),
  5 ≤ k → Odd k → Animal k P σ → Corners k P σ M x p →
  hull2 k P σ ≤ cell2 k + (∑ g ∈ Finset.range M,
      if (σ (x (g + 1)) - σ (x g)) % 2 = 0 then contactSame k (σ (x g)) (P (x (g + 1)) - P (x g))
      else contactNorm k (P (x (g + 1)) - P (x g))) +
    gapCross M (fun g => P (x (g + 1)) - P (x g)) (fun g => P (x (g + 1)) - P (x g))

/-- Disc bound. Only the nodes of cells with a hull corner are restricted. -/
def disc : Prop := ∀ (k n : ℕ) (P : Fin n → Point) (σ : Fin n → ℤ) M x p (δ : ℝ) (y : Fin n → Point),
  5 ≤ k → Odd k → Animal k P σ → Corners k P σ M x p → 0 ≤ δ → (∀ g < M, GridNode k δ (P (x g)) (y (x g))) →
  hull2 k P σ ≤ discConst k δ + phi M (fun z => 2 * (rad k + δ) * len z) (fun g => y (x (g + 1)) - y (x g))

/-- Nodes and masses for `k ≥ 7`. -/
def nodes_seven : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ)
  (u v : Fin m → Fin (m + 1)) (h : Fin m → ℤ), 7 ≤ k → Odd k → 2 ≤ m → Animal k P σ → Tree u v h k P σ →
  ∃ y μ, Nodes P u v h y μ k ∧ (∀ e, leafMass k + co k / 2 ≤ mass u v μ e) ∧
    ∑ e, mass u v μ e ≤ co k * m - si k * (1 - si k) / co k

/-- Nodes and masses for `k = 5`: the total for any tree, with a branch cell, and with a single branch cell of
degree 3 whose sides are consecutive. A cell with sides `d-1, d+1, d+5` is moved towards `d`. -/
def nodes_five : Prop := ∀ (m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ)
  (u v : Fin m → Fin (m + 1)) (h : Fin m → ℤ), 2 ≤ m → Animal 5 P σ → Tree u v h 5 P σ →
  ∃ y μ, Nodes P u v h y μ 5 ∧
    (∀ (i : Fin (m + 1)) (d : ℤ), out u v h 5 i = {(d - 1 : ZMod (2 * 5)), (d + 1 : ZMod (2 * 5)),
        (d + 5 : ZMod (2 * 5))} →
      y i = P i + (si 5 / 2) • unit (d * ang 5) ∧ ∀ e, (u e = i ∧ (h e : ZMod (2 * 5)) = d + 5) ∨
        (v e = i ∧ (h e + 5 : ZMod (2 * 5)) = d + 5) → μ e i = (1 + si 5) / (2 * co 5)) ∧
    ∑ e, mass u v μ e ≤ co 5 * m - 224 / 1000 ∧
    ((∃ i, 3 ≤ (out u v h 5 i).card) → ∑ e, mass u v μ e ≤ co 5 * m - 286 / 1000) ∧
    ((∃ (i : Fin (m + 1)) (d : ℤ), out u v h 5 i =
      {(d - 2 : ZMod (2 * 5)), (d : ZMod (2 * 5)), (d + 2 : ZMod (2 * 5))} ∧
      ∀ j ≠ i, (out u v h 5 j).card ≤ 2) → ∑ e, mass u v μ e ≤ co 5 * m - 448 / 1000)

/-- Up to three cells every animal is one-sided. (At `k = 3` hull corners lie in several cells.) -/
def small : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ), 5 ≤ k → Odd k → m ≤ 2 →
  Animal k P σ → OneSided k P σ

/-- The hull of a one-sided animal is a polygon of `𝒫_m`. -/
def polygon : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ), 5 ≤ k → Odd k →
  Animal k P σ → OneSided k P σ → ∃ h L, Chains.Polygon k m h L ∧ Chains.value k h L = hull2 k P σ

/-! ### B: words -/

/-- Ordered words without overlaps are packings. -/
def word_packing : Prop := ∀ (k m : ℕ) (h : ℕ → ℤ), 5 ≤ k → Odd k → Ordered k m h → Clear k m h →
  packing k (radius k) (fun i : Fin (m + 1) => centre k h i) (fun i => ((i.val : ℝ) + 1) * (π / k))

/-- One ordered word without overlaps has a hull at least as large as every polygon of `𝒫_m`. -/
def realize : Prop := ∀ k m : ℕ, 5 ≤ k → Odd k → ∃ h, Ordered k m h ∧ Clear k m h ∧
  ∀ h' L, Chains.Polygon k m h' L → Chains.value k h' L ≤ 2 * volume.real (wordHull k m h)

/-- Every sorted word with a legal base is a lower bound. -/
def path_value : Prop := ∀ (k m : ℕ) (h : ℕ → ℤ) (a b : ℤ), 5 ≤ k → Odd k → 1 ≤ m →
  (∀ i < m, (h i - i) % 2 = 0) → (∀ i j, i < j → j < m → h i ≤ h j + 1) →
  (a - h 0) % 2 = 1 → (b - h (m - 1)) % 2 = 0 → |a - b| ≤ 2 → (∀ i < m, a ≤ h i + k + 1 ∧ h i - 1 ≤ b) →
  Reaches k m (pathValue k m h a b)

/-- Three explicit lower bounds reached by path polygons. -/
def rounded : Prop := ∀ k m : ℕ, 9 ≤ k → Odd k → 3 ≤ m → m + 1 ≤ k → Reaches k m (lowerRounded k m)
def uniform : Prop := ∀ k m : ℕ, 31 ≤ k → Odd k → 3 ≤ m → m + 1 ≤ k → Reaches k m (lowerUniform (ang k) m)
def block : Prop := ∀ k q : ℕ, 7 ≤ k → Odd k →
  Reaches k (k + 2 * q) (lowerBlock k 1 q) ∧ Reaches k (k + 1 + 2 * q) (lowerBlock k 2 q)

/-- Explicit words for `k = 5` and `k = 7`. -/
def words_five : Prop := ∀ m : ℕ, 2 ≤ m → Reaches 5 m (five (m + 1))
def words_seven : Prop := ∀ m : ℕ, 2 ≤ m → Reaches 7 m (seven (m + 1))

/-! ### C: sums of sines and transfer, also for D -/

/-- The sine inequality (S), with linear charges `b`. -/
def sine : Prop := ∀ (k : ℕ) (W b : Fin k → ℝ), 5 ≤ k → Odd k →
  let μ := ∑ i, W i; let avg := (∑ i, b i) / k
  (∑ i, ∑ j, W i * W j * |sin (((i.val : ℝ) - j.val) * ang k)|) / 2 + ∑ i, b i * W i ≤
    alpha k * μ ^ 2 + μ * avg + ((∑ i, ∑ j, b i * b j *
      ((if i = j then 2 * cos (ang k) else if (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val then -1 else 0) /
        (2 * sin (ang k)))) + k * tan (ang k / 2) * avg ^ 2) / 2

/-- The hub gap `g₀` misses only edge `e₀`, whose vector is arbitrary. No extra term. -/
def direct : Prop := ∀ (k m M : ℕ) (κ q : ℝ) (N : Point → ℝ) (G : AddSubgroup ℝ) (a b : Fin m → ℕ) (w : Fin m → ℝ)
  (x : Fin m → Point) (g₀ : ℕ) (e₀ : Fin m), 5 ≤ k → Odd k → Gauge N → Labels M a b → g₀ < M →
  ¬ Uses a b e₀ g₀ → (∀ e, e ≠ e₀ → Uses a b e g₀ ∧ w e ∈ G ∧ 0 ≤ w e ∧ InPoly k κ (w e) (x e)) →
  q ∈ G → ∑ e ∈ Finset.univ.erase e₀, w e ≤ q →
  Star k κ N G q 0 (x e₀) (Bipartite a b) (phi M N (total a b x))

/-- Every gap misses mass at least `h` out of `W`. The extra term
is `αh²`, or zero if `h` is the least positive mass, as for whole edges and `h = 1`. -/
def transfer : Prop := ∀ (k m M : ℕ) (κ h W extra : ℝ) (N : Point → ℝ) (G : AddSubgroup ℝ) (a b : Fin m → ℕ)
  (w : Fin m → ℝ) (x : Fin m → Point), 5 ≤ k → Odd k → Gauge N → Labels M a b → 1 ≤ M → 0 < h →
  h ∈ G → W ∈ G → (extra = alpha k * h ^ 2 ∨ extra = 0 ∧ ∀ g ∈ G, 0 < g → h ≤ g) →
  (∀ e, w e ∈ G ∧ 0 ≤ w e ∧ InPoly k κ (w e) (x e)) → ∑ e, w e ≤ W →
  (∀ g < M, ∃ S : Finset (Fin m), (∀ e, Uses a b e g → e ∈ S) ∧ ∑ e ∈ S, w e ≤ W - h) →
  (∃ l : ℤ, Star k κ N G (W - h) extra (h • ray k κ l) (Bipartite a b) (phi M N (total a b x))) ∨
  (¬ Bipartite a b ∧ Triangle k κ N G W (phi M N (total a b x)))

/-! ### C and D: everything else loses -/

def loses_seven : Prop := ∀ (k m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ), 7 ≤ k → Odd k → 3 ≤ m →
  Animal k P σ → ¬ OneSided k P σ → ∃ X, hull2 k P σ < X ∧ Reaches k m X

/-- Only `≤`, since the bound of `D/Small.lean` gives no more for two-sided paths with `n ≤ 12`. -/
def loses_five : Prop := ∀ (m : ℕ) (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ), 3 ≤ m →
  Animal 5 P σ → ¬ OneSided 5 P σ → Reaches 5 m (hull2 5 P σ)

end Target
end OddHulls

module

public import Tuza32.Designs

@[expose] public section

/-!
# The filled design `F(n)`: the statement the margin job consumes

Paper: tuza32-w11-opus-lower/RESULT.md §2 (S-structured designs, type counts) with
tuza32-w12-sol-read/REVIEW.md; symb.setup / fam2.types_of_S give the counts.

**Layout** (the same for every even `n`; it is w5/w11 `build.structure(n)`):
vertex `0` is the anchor `x`, vertex `1` is `u`, and the labels `2, …, n−1` form the pairs
`{2+2i, 3+2i}`, `i < m = (n−2)/2`. The pairs are grouped into clusters, in this order:
* a **star** on pairs `0..3` when `n ≡ 4 (mod 6)`, leave `R = {2-4, 2-6, 2-8, 5-7, 3-9}`;
* then a **tripole** on the next 3 pairs when the number of remaining pairs is odd,
  base `c = 2 + 2·nStar`: `R = {(c+1)-(c+2), (c+3)-(c+4), c-(c+5)}`;
* then **dipoles** on consecutive pairs of pairs, base `b`: `R = {(b+1)-(b+2), b-(b+3)}`
  (so the two diagonals `b-(b+2)`, `(b+1)-(b+3)` stay in the design graph).
The specials (star, tripole) are the first `nSpec n` pairs. In `F(n) = F(12t+s+2)` the special
group `S` is the labels `2 .. s+1`, followed by `t` groups of 12 labels (three dipoles each).

**Design.** `K_n` is cut into: the x-triangles `{0, 2+2i, 3+2i}`, the leave `R` plus the edge
`0-1`, and the triangles of `B`. So `B` is a triangle decomposition of `fGraph n`: all pairs
`{a,b}` with `1 ≤ a < b < n`, not a pair `{2+2i, 3+2i}` and not in `R`.

**u-condition.** A triangle of `B` through `u` has its other two vertices in different clusters.

**Type of a triangle** (fam2's key, with a special vertex named by its global pair index):
`(special pair indices, contains u?, multiplicities of the dipoles it meets)`, all multisets.
`table r` lists, for the class `r = n % 12`, every type with count `a + b·t + c·t²`
(`t = tOf n`, `s = schS r`, `n = 12t + s + 2`); `want n k` evaluates it. `FSpec n B` says that
`B` is such a design with exactly these counts.
-/

namespace Tuza32.Spec

open Tuza32.Designs

/-- Size `s` of the special group by `n % 12` (filler `D_{s+2}` of w6). -/
def schS : ℕ → ℕ
  | 6 => 16
  | 8 => 18
  | 10 => 20
  | 0 => 22
  | 4 => 26
  | _ => 0

/-- Number of 12-groups: `n = 12 t + s + 2`. -/
def tOf (n : ℕ) : ℕ := (n - 2 - schS (n % 12)) / 12

/-- The first order of each even class from which the uniform route runs (w11 §6). -/
def classStart : ℕ → ℕ
  | 2 => 38
  | 6 => 54
  | 8 => 56
  | 10 => 58
  | 0 => 60
  | 4 => 64
  | _ => 0

def nPairs (n : ℕ) : ℕ := (n - 2) / 2
def nStar (n : ℕ) : ℕ := if n % 6 = 4 then 4 else 0
def nTri (n : ℕ) : ℕ := if (nPairs n - nStar n) % 2 = 1 then 3 else 0
/-- Number of pairs in special clusters (star and tripole). -/
def nSpec (n : ℕ) : ℕ := nStar n + nTri n
/-- Pair index of a label `v ≥ 2`. -/
def pidx (v : ℕ) : ℕ := (v - 2) / 2
/-- First label of the dipoles. -/
def dipBase (n : ℕ) : ℕ := 2 + 2 * nSpec n

/-- Cluster number of a label `v ≥ 2`: `0` star, `1` tripole, `2 + j` the `j`-th dipole. -/
def cid (n v : ℕ) : ℕ :=
  if pidx v < nStar n then 0 else if pidx v < nSpec n then 1 else 2 + (pidx v - nSpec n) / 2

/-- `{a, b}` (with `a < b`) is a leave edge of the layout. -/
def leaveR (n a b : ℕ) : Prop :=
  (nStar n = 4 ∧ ((a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 6) ∨ (a = 2 ∧ b = 8) ∨ (a = 5 ∧ b = 7) ∨
      (a = 3 ∧ b = 9))) ∨
  (nTri n = 3 ∧ ((a = 2 * nStar n + 3 ∧ b = 2 * nStar n + 4) ∨
      (a = 2 * nStar n + 5 ∧ b = 2 * nStar n + 6) ∨ (a = 2 * nStar n + 2 ∧ b = 2 * nStar n + 7))) ∨
  (dipBase n ≤ a ∧ (a - dipBase n) / 4 = (b - dipBase n) / 4 ∧
    (((a - dipBase n) % 4 = 1 ∧ (b - dipBase n) % 4 = 2) ∨
      ((a - dipBase n) % 4 = 0 ∧ (b - dipBase n) % 4 = 3)))

instance (n a b : ℕ) : Decidable (leaveR n a b) := by unfold leaveR; infer_instance

/-- `{a, b}` (with `a < b`) is an edge of the design graph. -/
def Req (n a b : ℕ) : Prop :=
  1 ≤ a ∧ a < b ∧ b < n ∧ ¬ (2 ≤ a ∧ pidx a = pidx b) ∧ ¬ leaveR n a b

instance (n a b : ℕ) : Decidable (Req n a b) := by unfold Req; infer_instance

/-- The design graph: `K_n` minus the edges at `x = 0`, the pairs and the leave. -/
def fGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := Req n (min x.val y.val) (max x.val y.val)
  symm := ⟨fun x y h => by rwa [min_comm, max_comm]⟩
  loopless := ⟨fun x h => by simp [Req] at h⟩

/-- Type of a triangle. -/
abbrev Key := Multiset ℕ × Bool × Multiset ℕ

/-- A type written with lists. -/
def K (sv : List ℕ) (hu : Bool) (dd : List ℕ) : Key := ((sv : Multiset ℕ), hu, (dd : Multiset ℕ))

/-- The type of a vertex set (given by its labels). -/
def tkey (n : ℕ) (ms : Multiset ℕ) : Key :=
  let dl := (ms.filter (fun v => 2 ≤ v ∧ nSpec n ≤ pidx v)).map (cid n)
  ((ms.filter (fun v => 2 ≤ v ∧ pidx v < nSpec n)).map pidx, decide (1 ∈ ms),
    dl.dedup.map (fun j => dl.count j))

/-- The type of a triangle of `Fin n`. -/
def ttype (n : ℕ) (b : Finset (Fin n)) : Key := tkey n (b.val.map Fin.val)

/-- Type-count table of class `n % 12` (from w11 symb.setup): entry `(k, a, b, c)` means the
design has `a + b t + c t^2` triangles of type `k`, `t = tOf n`; types not listed have none. -/
def table : ℕ → List (Key × ℤ × ℤ × ℤ)
  | 2 => [
      (K [] false [1,1,1], 0, -14, 24),
      (K [] false [2,1], 0, 6, 0),
      (K [] true [1,1], 0, 6, 0)]
  | 6 => [
      (K [] false [1,1,1], 24, 50, 24),
      (K [] false [2,1], 8, 6, 0),
      (K [] true [1,1], 8, 6, 0)]
  | 8 => [
      (K [] false [1,1,1], 4, 22, 24),
      (K [] false [2,1], 5, 6, 0),
      (K [] true [1,1], 3, 6, 0),
      (K [0] false [1,1], 7, 12, 0),
      (K [0] false [2], 1, 0, 0),
      (K [0] true [1], 2, 0, 0),
      (K [0,1] false [1], 3, 0, 0),
      (K [0,2] false [1], 3, 0, 0),
      (K [1] false [1,1], 8, 12, 0),
      (K [1] true [1], 2, 0, 0),
      (K [1,2] false [1], 3, 0, 0),
      (K [2] false [1,1], 8, 12, 0),
      (K [2] true [1], 2, 0, 0)]
  | 10 => [
      (K [] false [1,1,1], 3, 18, 24),
      (K [] false [2,1], 5, 6, 0),
      (K [] true [1,1], 2, 6, 0),
      (K [0] false [1,1], 8, 12, 0),
      (K [0] true [1], 2, 0, 0),
      (K [0,1] false [1], 3, 0, 0),
      (K [0,2] false [1], 2, 0, 0),
      (K [0,2,3] false [], 1, 0, 0),
      (K [0,3] false [1], 1, 0, 0),
      (K [1] false [1,1], 6, 12, 0),
      (K [1] true [1], 2, 0, 0),
      (K [1,2] false [1], 3, 0, 0),
      (K [1,3] false [1], 4, 0, 0),
      (K [2] false [1,1], 7, 12, 0),
      (K [2] true [1], 2, 0, 0),
      (K [2,3] false [1], 3, 0, 0),
      (K [3] false [1,1], 6, 12, 0),
      (K [3] false [2], 1, 0, 0),
      (K [3] true [1], 2, 0, 0)]
  | 0 => [
      (K [] false [1,1,1], 16, 38, 24),
      (K [] false [2,1], 5, 6, 0),
      (K [] true [1,1], 5, 6, 0),
      (K [0] false [1,1], 10, 12, 0),
      (K [0] false [2], 2, 0, 0),
      (K [0] true [1], 2, 0, 0),
      (K [0,1] false [1], 3, 0, 0),
      (K [0,2] false [1], 3, 0, 0),
      (K [1] false [1,1], 12, 12, 0),
      (K [1] true [1], 2, 0, 0),
      (K [1,2] false [1], 3, 0, 0),
      (K [2] false [1,1], 11, 12, 0),
      (K [2] false [2], 1, 0, 0),
      (K [2] true [1], 2, 0, 0)]
  | 4 => [
      (K [] false [1,1,1], 2, 6, 24),
      (K [] false [2,1], 3, 6, 0),
      (K [] true [1,1], 4, 6, 0),
      (K [0] false [1,1], 4, 12, 0),
      (K [0] false [2], 1, 0, 0),
      (K [0] true [1], 2, 0, 0),
      (K [0,1] false [1], 1, 0, 0),
      (K [0,1,3] false [], 1, 0, 0),
      (K [0,1,6] false [], 1, 0, 0),
      (K [0,2] false [1], 2, 0, 0),
      (K [0,2,6] false [], 1, 0, 0),
      (K [0,3] false [1], 1, 0, 0),
      (K [0,4] false [1], 4, 0, 0),
      (K [0,5] false [1], 3, 0, 0),
      (K [0,5,6] false [], 1, 0, 0),
      (K [0,6] false [1], 1, 0, 0),
      (K [1] false [1,1], 7, 12, 0),
      (K [1] false [2], 1, 0, 0),
      (K [1,2] false [1], 2, 0, 0),
      (K [1,2,3] false [], 1, 0, 0),
      (K [1,3] false [1], 1, 0, 0),
      (K [1,3,5] false [], 1, 0, 0),
      (K [1,4] false [1], 1, 0, 0),
      (K [1,4] true [], 1, 0, 0),
      (K [1,4,5] false [], 1, 0, 0),
      (K [1,4,6] false [], 1, 0, 0),
      (K [1,5] false [1], 1, 0, 0),
      (K [1,5] true [], 1, 0, 0),
      (K [1,6] false [1], 2, 0, 0),
      (K [2] false [1,1], 3, 12, 0),
      (K [2] true [1], 1, 0, 0),
      (K [2,3] false [1], 3, 0, 0),
      (K [2,4] false [1], 4, 0, 0),
      (K [2,5] false [1], 3, 0, 0),
      (K [2,5] true [], 1, 0, 0),
      (K [2,6] false [1], 3, 0, 0),
      (K [3] false [1,1], 4, 12, 0),
      (K [3] false [2], 1, 0, 0),
      (K [3,4] false [1], 3, 0, 0),
      (K [3,4] true [], 1, 0, 0),
      (K [3,5] false [1], 3, 0, 0),
      (K [3,6] false [1], 3, 0, 0),
      (K [3,6] true [], 1, 0, 0),
      (K [4] false [1,1], 4, 12, 0),
      (K [4,5] false [1], 2, 0, 0),
      (K [4,6] false [1], 2, 0, 0),
      (K [5] false [1,1], 5, 12, 0),
      (K [5,6] false [1], 2, 0, 0),
      (K [6] false [1,1], 5, 12, 0),
      (K [6] true [1], 1, 0, 0)]
  | _ => []

/-- Evaluate a table at `t`. -/
def evalTab (L : List (Key × ℤ × ℤ × ℤ)) (t : ℤ) (k : Key) : ℤ :=
  (L.map fun e => if e.1 = k then e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 else 0).sum

/-- The required number of triangles of type `k` in `F(n)`. -/
def want (n : ℕ) (k : Key) : ℤ := evalTab (table (n % 12)) (tOf n) k

/-- The u-condition. -/
def UCond (n : ℕ) (B : Finset (Finset (Fin n))) : Prop :=
  ∀ b ∈ B, ∀ z ∈ b, z.val = 1 → ∀ v ∈ b, ∀ w ∈ b, v ≠ w → v.val ≠ 1 → w.val ≠ 1 →
    cid n v.val ≠ cid n w.val

/-- **The design `F(n)`**: a triangle decomposition of `fGraph n` with the u-condition and
the type counts of `table (n % 12)` at `t = tOf n`. -/
structure FSpec (n : ℕ) (B : Finset (Finset (Fin n))) : Prop where
  td : IsTriangleDecomposition (fGraph n) B
  ucond : UCond n B
  counts : ∀ k, ((B.filter (fun b => ttype n b = k)).card : ℤ) = want n k

end Tuza32.Spec

module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.ByContra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Maximum bipartite graphs with a unique minimum dominating set

G. Koch and D. Narayan, *Maximal bipartite graphs with a unique minimum dominating set*,
arXiv:2511.01719v1 (2025), Conjecture 1: a bipartite graph without isolated vertices, of order
`n`, whose domination number `γ ≥ 2` is attained by a unique dominating set, with `n ≥ 3γ`, has
at most `m(n, γ)` edges, for an explicit `m`; the construction of their Theorem 4 uses a
corrected summation limit `Φ`.

The targets below give the exact maximum for every `n ≥ 3γ` and `γ ≥ 2`, write `t = n - 3γ`,
`B = n - γ + 2(γ - 1)(t + 1)`, `x₊ = max x 0` and floor division:

* `KN.sharp_maximum`: `B + ⌊(2γ-4-t)₊²/8⌋ + ⌊(t-2γ+3)₊²/4⌋`, attained by a connected graph;
* `KN.perfect_sharp_maximum`: `B + ⌊(γ-2-t)₊²/2⌋ + ⌊(t-2γ+3)₊²/4⌋` for perfectly dominated
  graphs (the centers are independent and every other vertex has exactly one center neighbor);
* `KN.perfect_attains_iff`: a perfectly dominated graph attains the unrestricted maximum exactly
  when `t = 0` or `t ≥ 2γ - 6`; `KN.sharing_gain_at` and `KN.thirteen_four` give examples;
* `KN.Net.extremal_classification`: all extremal graphs for `n > 3γ`;
* in `Perfect.Stars`, the sharp bound for perfectly dominated graphs with prescribed center
  degrees and with a prescribed split, and a family exceeding the Case 3 count in the proof of
  Theorem 4 (pp. 5–7).

## The graph model

`KN.Net V` is a finite graph on the vertex type `V`: a symmetric relation `G`, a Boolean proper
coloring `col` (so `G` is bipartite and loopless), no isolated vertex, and a set `D` that
dominates (`Perfect.Dom`: every vertex is in `D` or adjacent to a member) and equals every
dominating set of at most `|D|` vertices. So `D` is the unique minimum dominating set and
`γ = |D|`. `Net.edges` counts the pairs `(x, y)` with `col x = false`, `col y = true` and
`G x y`, that is, each edge once. Connectedness (`Perfect.Connected`) is required only of the
witnesses (`KN.Realized`), whose last flag asks for perfect domination when it is `true`.

`Perfect.Stars a b V` describes a perfectly dominated graph by its `a + b` centers (`root`) and
the owner map `own` sending every other vertex to its unique center neighbor; `pool i` holds the
vertices owned by center `i`, `p i` and `q j` are the pool sizes on the two sides, `P`, `Q` their
totals. `PerfectGraph` says each center is adjacent exactly to its pool and other edges join pools
of opposite sides; `UniqueMin` says the centers are the unique minimum dominating set; `edges`
lists each edge once. `encoding` shows every perfectly dominated bipartite graph has this form.
-/

namespace Perfect
open Finset
open scoped Classical
noncomputable section

abbrev C (a b : ℕ) := Fin a ⊕ Fin b
variable {a b : ℕ} {V : Type} [Fintype V]

def side : C a b → Bool := Sum.elim (fun _ => false) (fun _ => true)

structure Stars (a b : ℕ) (V : Type) where
  root : C a b → V
  own : V → C a b
  section_root : ∀ i, own (root i) = i

def Dom (G : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x, ∃ y ∈ S, x = y ∨ G x y

def Connected (G : V → V → Prop) : Prop :=
  ∀ S : V → Prop, (∀ x y, S x → G x y → S y) → ∀ x y, S x → S y

namespace Stars
variable (s : Stars a b V) (G : V → V → Prop)

def leaf (x : V) := x ≠ s.root (s.own x)
def pool (i : C a b) := univ.filter fun x => s.own x = i ∧ s.leaf x
def D := univ.image s.root

/-- Exactly the star edges and arbitrary opposite-side leaf edges. -/
structure PerfectGraph : Prop where
  sym : ∀ {x y}, G x y → G y x
  star : ∀ i x, G (s.root i) x ↔ x ∈ s.pool i
  cross : ∀ {x y}, s.leaf x → s.leaf y → G x y → side (s.own x) ≠ side (s.own y)

def UniqueMin := Dom G s.D ∧ ∀ S, Dom G S → S.card ≤ s.D.card → S = s.D

def color (x : V) := if s.leaf x then !(side (s.own x)) else side (s.own x)

variable {s G}

def block (s : Stars a b V) (G : V → V → Prop) (i j : C a b) :=
  (s.pool i ×ˢ s.pool j).filter fun z => G z.1 z.2

variable (s G)

def p (i : Fin a) := (s.pool (.inl i)).card
def q (j : Fin b) := (s.pool (.inr j)).card
def P := ∑ i, s.p i
def Q := ∑ j, s.q j

def leaves := univ.filter s.leaf

/-- Orient a star edge from its leaf, and a leaf edge from the pool
of an inl center. This counts each undirected edge once. -/
def starEdges := s.leaves.image (fun x => (x, s.root (s.own x)))
def boxes (ij : Fin a × Fin b) := s.block G (.inl ij.1) (.inr ij.2)
def edges := s.starEdges ∪ univ.biUnion (s.boxes G)

def loss (p : Fin a → ℕ) (q : Fin b → ℕ) := ∑ i, ∑ j, min (p i) (q j)

def optimum (p : Fin a → ℕ) (q : Fin b → ℕ) :=
  (∑ i, p i) + (∑ j, q j) + (∑ i, p i) * (∑ j, q j) - loss p q

/-- Realize arbitrary pool sizes, even when one index type is empty. -/
abbrev Vertex (d : C a b → ℕ) := Σ i, Option (Fin (d i))

def split (a b P Q : ℕ) := P + Q + P*Q - 2*a*b - min (P-2*a) (Q-2*b)

/-- Some connected perfectly dominated graph without isolated vertices, with `a` and `b`
centers as its unique minimum dominating set and pool totals `P`, `Q`, has exactly `E` edges. -/
def Realized (a b P Q E : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (s : Stars a b V) (G : V → V → Prop),
    s.PerfectGraph G ∧ s.UniqueMin G ∧ (∀ x, ∃ y, G x y) ∧ Connected G ∧
    s.P = P ∧ s.Q = Q ∧ (s.edges G).card = E

/-- The larger, intended Case 3 count from the construction in Theorem 4. -/
def kochNarayan (a t : ℕ) :=
  4*a + 2*a^2 + (a+1)*(2*a+1) + 2*t*(2*a+1) + t*(t+1)

variable {s G}

/-- **Encoding.** A bipartite graph with an indexed independent set of centers, each other
vertex adjacent to exactly one center, has an owner map making it a `PerfectGraph`. -/
theorem encoding (G : V → V → Prop) (sym : ∀ {x y}, G x y → G y x)
    (col : V → Bool) (bip : ∀ {x y}, G x y → col x ≠ col y)
    (r : C a b → V) (inj : Function.Injective r) (colors : ∀ i, col (r i) = side i)
    (indep : ∀ i j, ¬G (r i) (r j))
    (perfect : ∀ x, x ∉ univ.image r → ∃! i, G (r i) x) :
    ∃ s : Stars a b V, s.root = r ∧ s.PerfectGraph G := by
  sorry

variable (s G)

/-- **Edge list.** `edges` contains each edge of `G` in exactly one orientation. -/
theorem edge_list (g : s.PerfectGraph G) (x y : V) :
    (G x y ↔ (x,y) ∈ s.edges G ∨ (y,x) ∈ s.edges G) ∧
    ¬ ((x,y) ∈ s.edges G ∧ (y,x) ∈ s.edges G) := by
  sorry

/-- **Prescribed center degrees, upper bound.** At most `P + Q + PQ - ∑ᵢⱼ min(pᵢ, qⱼ)` edges. -/
theorem prescribed_upper (g : s.PerfectGraph G) (u : s.UniqueMin G) :
    (s.edges G).card ≤ optimum s.p s.q := by
  sorry

/-- **Prescribed center degrees, attained** for all degrees at least two; connected when both
sides have centers. -/
theorem prescribed_attain (p : Fin a → ℕ) (q : Fin b → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hq : ∀ j, 2 ≤ q j) :
    ∃ (s : Stars a b (Vertex (Sum.elim p q))) (G : Vertex (Sum.elim p q) →
        Vertex (Sum.elim p q) → Prop),
      s.PerfectGraph G ∧ s.UniqueMin G ∧ (∀ x, ∃ y, G x y) ∧
      (0 < a → 0 < b → Connected G) ∧
      s.p = p ∧ s.q = q ∧ (s.edges G).card = optimum p q := by
  sorry

/-- **Prescribed split, upper bound.** Without isolated vertices, at most
`P + Q + PQ - 2ab - min(P - 2a, Q - 2b)` edges. -/
theorem split_upper (s : Stars a b V) (G : V → V → Prop) (g : s.PerfectGraph G)
    (u : s.UniqueMin G) (ni : ∀ x, ∃ y, G x y) :
    (s.edges G).card ≤ split a b s.P s.Q := by
  sorry

/-- **Prescribed split, attained** by a connected graph for `a, b ≥ 1`, `P ≥ 2a`, `Q ≥ 2b`. -/
theorem split_attain {P Q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : 2*a ≤ P) (hq : 2*b ≤ Q) :
    Realized a b P Q (split a b P Q) := by
  sorry

/-- **Theorem 4, Case 3, exceeded.** For `γ = 2a`, `a ≥ 2`, `n = 7a + 1 + 2t`, `t ≥ 1`, a
connected witness with the same split has `(a - 1)t` more edges than the Case 3 count. -/
theorem case3_exceeded (a t : ℕ) (ha : 2 ≤ a) (ht : 1 ≤ t) :
    Realized a a (3*a+1+t) (2*a+t) (kochNarayan a t + (a-1)*t) ∧
    kochNarayan a t < kochNarayan a t + (a-1)*t ∧
    a+a+(3*a+1+t)+(2*a+t) = 7*a+1+2*t ∧ 3*(2*a) ≤ 7*a+1+2*t := by
  sorry

/-- **The same family, unpacked** with ordinary vertex counts, coloring, part sizes, domination
number and perfect domination. -/
theorem case3_family (a t : ℕ) (ha : 2 ≤ a) (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (s : Stars a a V) (G : V → V → Prop),
      Fintype.card V = 7*a+1+2*t ∧
      (∀ x y, G x y → G y x) ∧ (∀ x y, G x y → s.color x ≠ s.color y) ∧
      (∀ x, ∃ y, G x y) ∧ Connected G ∧
      (univ.filter fun x => s.color x = false).card = 3*a+t ∧
      (univ.filter fun x => s.color x = true).card = 4*a+1+t ∧
      s.D.card = 2*a ∧ s.UniqueMin G ∧
      (∀ x ∈ s.D, ∀ y ∈ s.D, ¬G x y) ∧
      (∀ x ∉ s.D, ∃! y, y ∈ s.D ∧ G x y) ∧
      (s.edges G).card = kochNarayan a t + (a-1)*t ∧
      kochNarayan a t < (s.edges G).card := by
  sorry

/-- **Quadratic gain.** Along `t = a` the excess over the Case 3 count is at least `n²/200`. -/
theorem case3_quadratic (a : ℕ) (ha : 2 ≤ a) :
    Realized a a (4*a+1) (3*a) (kochNarayan a a + (a-1)*a) ∧
    (9*a+1)^2 ≤ 200*((a-1)*a) := by
  sorry

/-- **Seventeen vertices.** At `γ = 4`, `n = 17`: 44 edges against the Case 3 count 43. -/
theorem case3_seventeen : Realized 2 2 8 5 44 ∧ kochNarayan 2 1 = 43 := by
  sorry

end Stars
end
end Perfect

/-! ## The unrestricted problem -/

namespace KN

def H (a b r s : ℤ) := 2*a*b + 2*b*r + 2*a*s + r*s
def F (a b r s : ℤ) := H a b r s + (a-1)*(r-s)-s
def base (g t : ℤ) := 2*(g-1)*(t+1)
def gain (c : ℤ) := (max c 0)^2 / 8
def tailGain (c : ℤ) := (max c 0)^2 / 4
def best (g t : ℤ) := base g t + gain (2*g-4-t) + tailGain (t-2*g+3)

end KN

namespace KN
open Finset
open scoped Classical
noncomputable section

def bit (p : Prop) : ℤ := if p then 1 else 0

variable {V : Type} [Fintype V]

/-- Unrestricted input graph. No structural condition on the minimum set. -/
structure Net (V : Type) where
  G : V → V → Prop
  col : V → Bool
  D : Finset V
  sym : ∀ {x y}, G x y → G y x
  bip : ∀ {x y}, G x y → col x ≠ col y
  live : ∀ x, ∃ y, G x y
  dom : Perfect.Dom G D
  uniq : ∀ S, Perfect.Dom G S → S.card ≤ D.card → S = D

namespace Net
variable (M : Net V)

def A (c : Bool) := M.D.filter fun i => M.col i = c
def U (c : Bool) := univ.filter fun x => x ∉ M.D ∧ M.col x ≠ c
def I (x : V) := M.D.filter (M.G x)
def pool (i : V) := univ.filter fun x => x ∉ M.D ∧ M.I x = {i}
def X (c : Bool) := (M.U c).filter fun x => 2 ≤ (M.I x).card
def full (x i : V) := ∀ v ∈ M.pool i, M.G x v
def isPerfect := (∀ i ∈ M.D, ∀ j ∈ M.D, ¬M.G i j) ∧
  ∀ x ∉ M.D, ∃! i, i ∈ M.D ∧ M.G x i

end Net
end
end KN

namespace KN
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

namespace Net
variable (M : Net V)

def miss (x i : V) := ∑ v ∈ M.pool i, bit (¬M.G x v)
def block (i j : V) := ∑ v ∈ M.pool j, M.miss v i
def excess (i : V) : ℤ := (M.pool i).card - (2 : ℤ)
def alpha (c : Bool) := ∑ i ∈ M.A c, M.excess i
def a (c : Bool) : ℤ := (M.A c).card
def r (c : Bool) : ℤ := M.alpha c + (M.X c).card

end Net
end
end KN

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (M : Net V)

/-- One ordered pair per undirected edge, oriented from false to true. -/
def edges : ℤ := ∑ x, ∑ y, bit (M.col x = false ∧ M.col y = true ∧ M.G x y)

end
end KN.Net

namespace KN
open Finset
open scoped Classical
noncomputable section

namespace Net
variable {V : Type} [Fintype V] (M : Net V)
def B (c : Bool) := best (M.a c + M.a (!c)) (M.r c + M.r (!c))

def total (n g : ℤ) := n-g + best g (n-3*g)

end Net
end
end KN

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {M : Net V} {c : Bool} {x y i j k u v w : V}

def uniform (M : Net V) (c : Bool) (i : V) :=
  ∃ z ∈ M.pool i, ∀ j ∈ M.A (!c), ∀ v ∈ M.pool j, ∀ u ∈ M.pool i,
    M.G v u ↔ u ≠ z

end
end KN.Net

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (M : Net V) (c : Bool)

def score := F (M.a c) (M.a (!c)) (M.r c) (M.r (!c))

/-- Intrinsic description up to relabeling. All extra vertices on the c side
are common neighbors if there is more than one center there. In that case
the opposite pools have no excess either. Each private block deletes precisely
the row of the designated pendant, consistently across the opposite side. -/
def standard :=
  M.X (!c) = ∅ ∧ (M.a c = 1 ∨ (M.alpha c = 0 ∧ M.r (!c) = 0)) ∧
  (∀ x ∈ M.X c, M.I x = M.A c ∧ ∀ j ∈ M.A (!c), M.full x j) ∧
  (∀ i ∈ M.A c, ∀ j ∈ M.A (!c), ¬M.G i j) ∧
  (∀ i ∈ M.A c, M.uniform c i)

variable {M c}

/-- With two centers the deleted edges can encode any function with no
singleton fibers. The other possibility has two disjoint two-edge stars. -/
def mapped (M : Net V) (i j : V) :=
  ¬M.G i j ∧ (∀ v ∈ M.pool j, M.miss v i = 1) ∧
    ∀ u ∈ M.pool i, ¬M.full u j → 2 ≤ M.miss u j

def doubleStar (M : Net V) (i j : V) :=
  M.G i j ∧ (M.pool i).card = 3 ∧ (M.pool j).card = 3 ∧
    ∃ x ∈ M.pool i, ∃ y ∈ M.pool j, ∀ u ∈ M.pool i, ∀ v ∈ M.pool j,
      M.G u v ↔ (u = x ↔ v = y)

def exceptional (M : Net V) (c : Bool) :=
  M.a c = 1 ∧ M.a (!c) = 1 ∧ M.r (!c) ≤ M.r c ∧
  ∃ i ∈ M.A c, ∃ j ∈ M.A (!c), M.mapped i j ∨ M.doubleStar i j

/-- **Extremal graphs for positive excess** `n > 3γ`. A graph attains the maximum exactly when,
for one orientation `c` of the sides, both sides have centers, the side parameters
(`a`: centers, `r`: excess private and shared vertices) are optimal, and the graph is the marked
construction (`standard`) or, only possible at `γ = 2`, one of the two-center patterns
(`exceptional`). -/
theorem extremal_classification (hg : 2 ≤ (M.D.card : ℤ))
    (hn : 3*(M.D.card : ℤ) < Fintype.card V) :
    M.edges = total (Fintype.card V) M.D.card ↔
    ∃ c, 1 ≤ M.a c ∧ 1 ≤ M.a (!c) ∧ M.score c = M.B c ∧
      (M.standard c ∨ M.exceptional c) := by
  sorry

end
end KN.Net

namespace KN
open Finset
open scoped Classical
noncomputable section

def Realized (n g m : ℤ) (perfect : Bool) :=
  ∃ (V : Type) (_ : Fintype V) (M : Net V),
    (Fintype.card V : ℤ) = n ∧ (M.D.card : ℤ) = g ∧ M.edges = m ∧
    Perfect.Connected M.G ∧ (perfect = true → M.isPerfect)

end
end KN

namespace KN

open scoped Classical

def allFormula (n g : ℤ) :=
  let t := n-3*g
  n-g + 2*(g-1)*(t+1) + (max (2*g-4-t) 0)^2 / 8 + (max (t-2*g+3) 0)^2 / 4

def perfectFormula (n g : ℤ) :=
  let t := n-3*g
  n-g + 2*(g-1)*(t+1) + (max (g-2-t) 0)^2 / 2 + (max (t-2*g+3) 0)^2 / 4

variable {n g : ℤ}

/-- **The unrestricted maximum (Conjecture 1, answered).** For `γ ≥ 2` and `n ≥ 3γ`, every
bipartite graph without isolated vertices of order `n` with a unique minimum dominating set of
size `γ` has at most `allFormula n γ` edges, and a connected such graph attains it. -/
theorem sharp_maximum (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.edges ≤ allFormula n g) ∧
    Realized n g (allFormula n g) false := by
  sorry

/-- **The perfectly dominated maximum**, attained by a connected perfectly dominated graph. -/
theorem perfect_sharp_maximum (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.isPerfect → M.edges ≤ perfectFormula n g) ∧
    Realized n g (perfectFormula n g) true := by
  sorry

/-- **When perfect domination is extremal.** Some perfectly dominated graph (connected or not)
attains the unrestricted maximum exactly when `n = 3γ` or `n - 3γ ≥ 2γ - 6`. -/
theorem perfect_attains_iff (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∃ (V : Type) (_ : Fintype V) (M : Net V), (Fintype.card V : ℤ) = n ∧
      (M.D.card : ℤ) = g ∧ M.isPerfect ∧ M.edges = allFormula n g) ↔
    n = 3*g ∨ n-3*g ≥ 2*g-6 := by
  sorry

/-- At `n = 4γ - 2` sharing a vertex between centers gains `⌊(γ-2)²/8⌋` edges. -/
theorem sharing_gain_at (g : ℤ) (hg : 2 ≤ g) :
    allFormula (4*g-2) g - perfectFormula (4*g-2) g = (g-2)^2/8 := by
  sorry

/-- At `γ = 4`, `n = 13` the two maxima are 22 and 21. -/
theorem thirteen_four : allFormula 13 4 = 22 ∧ perfectFormula 13 4 = 21 := by
  sorry

end KN

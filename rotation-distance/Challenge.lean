module

public import Mathlib

@[expose] public section

/-!
# The diameter of the rotation graph of binary trees

The rotation graph `rotationGraph n` has the binary trees with `n` internal nodes as vertices;
two trees are adjacent when one is obtained from the other by a single rotation. Its diameter is
the largest rotation distance between two such trees (OEIS A005152). Using `ediam`, the extended
diameter, the statement also says that the graph is connected.

Sleator, Tarjan and Thurston (*Rotation distance, triangulations, and hyperbolic geometry*,
J. Amer. Math. Soc. 1 (1988)) proved that the diameter is at most `2n - 6` for every `n ≥ 11`
and equals `2n - 6` for all sufficiently large `n`. Pournin (*The diameter of associahedra*,
Adv. Math. 259 (2014)) gave a combinatorial proof that it equals `2n - 6` for every `n ≥ 11`.
-/

namespace RotDist

/-- A binary tree: a leaf, or a node with a left and a right subtree. -/
inductive BinTree
  | leaf
  | node (l r : BinTree)

/-- The number of internal nodes of a binary tree. -/
def BinTree.size : BinTree → ℕ
  | .leaf => 0
  | .node l r => 1 + l.size + r.size

/-- `RightRotation s t`: `t` is obtained from `s` by one right rotation, which rewrites a node
`((a b) c)` as `(a (b c))`, at some node of `s`. -/
inductive RightRotation : BinTree → BinTree → Prop
  | root (a b c : BinTree) : RightRotation (.node (.node a b) c) (.node a (.node b c))
  | left {l l' : BinTree} (r : BinTree) :
      RightRotation l l' → RightRotation (.node l r) (.node l' r)
  | right (l : BinTree) {r r' : BinTree} :
      RightRotation r r' → RightRotation (.node l r) (.node l r')

/-- The rotation graph of binary trees with `n` internal nodes: two trees are adjacent when one
is obtained from the other by a single rotation (a right rotation, or its inverse, a left
rotation). -/
def rotationGraph (n : ℕ) : SimpleGraph {t : BinTree // t.size = n} :=
  SimpleGraph.fromRel fun s t => RightRotation s.1 t.1

/-- For every `n ≥ 11`, the rotation graph of binary trees with `n` internal nodes has diameter
`2n - 6`. -/
theorem rotation_graph_diameter (n : ℕ) (hn : 11 ≤ n) :
    (rotationGraph n).ediam = ((2 * n - 6 : ℕ) : ℕ∞) := by
  sorry

end RotDist

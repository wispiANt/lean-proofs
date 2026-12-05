module

public import Mathlib

@[expose] public section

/-!
# Binary trees and the rotation graph

The definitions of `Challenge.lean`, repeated for the proof development.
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

end RotDist

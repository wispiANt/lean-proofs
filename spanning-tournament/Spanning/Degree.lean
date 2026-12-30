module

public import Spanning.Basic

@[expose] public section
namespace Spanning
variable {n : Nat}

def Flex (T D : Digraph n) : Digraph n := fun a b => T a b ∧ D b a

open Classical in
noncomputable def indeg (T : Digraph n) (v : Fin n) : Nat :=
  ((List.finRange n).map fun w => if T w v then 1 else 0).sum

noncomputable def potential (T : Digraph n) : Nat :=
  ((List.finRange n).map fun v => indeg T v * indeg T v).sum

def Minimum (T D : Digraph n) : Prop :=
  Tournament T ∧ Subgraph T D ∧
    ∀ U, Tournament U → Subgraph U D → potential T ≤ potential U

def Transfer (T U : Digraph n) (x y : Fin n) : Prop :=
  x ≠ y ∧ indeg U x = indeg T x + 1 ∧ indeg U y + 1 = indeg T y ∧
    ∀ z, z ≠ x → z ≠ y → indeg U z = indeg T z

end Spanning

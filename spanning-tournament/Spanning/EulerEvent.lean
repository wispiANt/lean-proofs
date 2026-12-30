module

public import Spanning.EulerOrient
public import Spanning.EulerHits
public import Spanning.EulerTriple

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n : Nat}

def PermEntry (D : Digraph n) (X : List (Fin n)) (j : Fin n) : Prop :=
  ∃ i ∈ X, Forced D j i

noncomputable def locked (D : Digraph n) (X : List (Fin n)) :=
  (List.finRange n).filter fun j => decide (j ∉ X ∧ PermEntry D X j)

noncomputable def groups (D : Digraph n) (X : List (Fin n)) :=
  (List.finRange n).filter fun j => decide (j ∉ X ∧ ¬ PermEntry D X j)

def belongs (X : List (Fin n)) (j : Fin n) (x : Token n) : Bool :=
  decide (x.1 ∈ X.map some ∧ x.2 = some j)

def realFree (D : Digraph n) (X : List (Fin n)) (x : Token n) : Prop :=
  ∃ j ∈ groups D X, belongs X j x = true

def Fails (D : Digraph n) (X : List (Fin n)) (k : Nat) (s : List (Token n)) : Prop :=
  (locked D X).length + hits (belongs X) (groups D X) s ≤ k-1 ∧
  (X.length = 3 → ∀ j ∈ groups D X, s.any (belongs X j) = true →
    ∀ i ∈ X, digons D j i ∧ (some i,some j) ∈ s)

end Spanning.Euler

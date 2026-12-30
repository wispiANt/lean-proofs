module

public import Init

@[expose] public section
namespace Spanning

abbrev Digraph (n : Nat) := Fin n → Fin n → Prop
variable {n : Nat}

def Semicomplete (D : Digraph n) : Prop :=
  (∀ x, ¬ D x x) ∧ ∀ x y, x ≠ y → D x y ∨ D y x

def Tournament (T : Digraph n) : Prop :=
  Semicomplete T ∧ ∀ x y, T x y → ¬ T y x

def Subgraph (T D : Digraph n) : Prop := ∀ x y, T x y → D x y

/-- A directed walk avoiding all deleted vertices, including at its endpoints. -/
inductive Reach (D : Digraph n) (s : List (Fin n)) (x : Fin n) : Fin n → Prop
  | refl (hx : x ∉ s) : Reach D s x x
  | step {y z} (path : Reach D s x y) (arc : D y z) (hz : z ∉ s) : Reach D s x z

def Strong (D : Digraph n) (k : Nat) : Prop :=
  k < n ∧ ∀ s : List (Fin n), s.Nodup → s.length < k →
    ∀ x y, x ∉ s → y ∉ s → Reach D s x y

/-- Classes of Directed Graphs, p. 44, Conjecture 2.3.4. -/
theorem bangJensenJordan (k n : Nat) (hk : 1 ≤ k) (hn : 2*k + 1 ≤ n)
    (D : Digraph n) (hd : Semicomplete D) (hs : Strong D (2*k - 1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  sorry

end Spanning

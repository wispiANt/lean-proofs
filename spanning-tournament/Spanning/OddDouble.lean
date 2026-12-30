module

public import Spanning.OddOverlap
public import Spanning.CentreDouble

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

/-- Reverse x → y → z. A small obstruction cannot cross the second
reversal because of the degrees. To cross only the first it must place
z in the sink, which is impossible after reversing y → z. -/
theorem odd_double (t : Tournament T) (sub : Subgraph T D)
    (b : Bad 9 T X Y) (f : Floor 9 5 T) (a : X.length = 5) (big : 10 ≤ Y.length)
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Y) (q : entries T Y y = 4)
    (e : D y x) (arc : T y z) (back : D z y) (dy : indeg T y ≤ 9)
    (dz : 14 ≤ indeg T z) (order : 23 ≤ n) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad 9 V X Y ∧
      ∀ P Q, Bad 9 V P Q → min P.length Q.length ≤ 5 → Bad 9 T P Q := by
  exact centre_double t sub b f (by decide) a big hx hy hz (by omega) e arc back (by omega) dz

end Spanning

module

public import Spanning.CentreOverlap

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

/-- Four members of X and the four predecessors of y in Y exhaust the
new separator. Thus every old outneighbor of y in Y is in V, and every
old separator vertex beating y is in U. -/
theorem odd_overlap (t : Tournament T) (b : Bad 9 T X Y) (f : Floor 9 5 T)
    (a : X.length = 5) (big : 10 ≤ Y.length) (hx : x ∈ X) (hy : y ∈ Y)
    (q : entries T Y y = 4) (c : Bad 9 (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : min U.length V.length ≤ 5) :
    (∀ i ∈ Y, T y i → i ∈ V) ∧ (∀ i, i ∉ X → i ∉ Y → T i y → i ∈ U) := by
  exact centre_overlap t b f (by decide) a big hx hy (by omega) c hu hv small

end Spanning

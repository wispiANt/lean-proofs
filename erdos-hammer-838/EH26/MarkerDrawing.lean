module

public import EH26.MarkerLines

/-! Deterministic input to the last geometric step. Each
possible decision time has its own marker table. The three kinds of
triples below use only markers lying on separated branches. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane Erdos838.Geometry Erdos838.Extraction.Plane

structure Drawing where
  point : Nat → Point
  band : Nat → Band
  openGap : ∀ x, (band x).lo < (band x).hi
  face : Nat → Nat → Face

def Copy.Separates (a : Copy) (t x y : Nat) :=
  0 < a.tree t x ∧ a.tree t x < a.tree t y

inductive Compared (a : Copy) (x y z : Nat) : Nat → Nat → Nat → Prop
  | three {t} : a.Separates t x y → a.Separates t y z → Compared a x y z t t t
  | left {s t} : s < t → a.Separates s x y → a.tree s y = a.tree s z →
      a.Separates t y z → Compared a x y z s t t
  | right {s t} : s < t → a.Separates s y z → a.tree s x = a.tree s y →
      a.Separates t x y → Compared a x y z t t s

namespace Drawing
variable (R : Drawing) (a : Copy)

def cell (t x : Nat) := R.face t (a.tree t x)
def offers : Moves := fun t i => lift (R.face t i)
def interval (x : Nat) := constantBand (R.band x) (R.openGap x)

/-- The order, edge groups and signs are those of the representatives.
Nesting requires only membership of later vertices. -/
structure Support : Prop where
  left : ∀ x y, x < y → a.leaves y → (R.point x).x < (R.point y).x
  edge : ∀ x y, x < y → a.leaves y →
    (R.band x).contains (slope (R.point x) (R.point y)) ∧
    (R.band y).contains (slope (R.point x) (R.point y))
  sign : ∀ x y z, x < y → y < z → a.leaves z →
    Turns (dir (a.code.sign x y z)) (slope (R.point x) (R.point y)) (slope (R.point y) (R.point z))
  own : ∀ x, a.leaves x → ∀ t, 0 < a.tree t x → (R.cell a t x).region (R.point x)
  nested : ∀ x, a.leaves x → ∀ s t, s < t → 0 < a.tree s x → 0 < a.tree t x →
    ∀ p, corners (R.cell a t x) p → (R.cell a s x).region p

/-- Only vertical, three-vertex and interval endpoint incidences
are excluded, in exactly the roles that the local game tests. -/
structure Clear : Prop where
  vertical : ∀ x y, x < y → a.leaves y → ∀ t, a.Separates t x y →
    ClearPair (R.cell a t x) (R.cell a t y)
  lines : ∀ x y z, x < y → y < z → a.leaves z → ∀ i j k, Compared a x y z i j k →
    ClearTriple (R.cell a i x) (R.cell a j y) (R.cell a k z)
  ends : ∀ x y, x < y → a.leaves y → ∀ t, a.Separates t x y →
    ClearBand (R.cell a t x) (R.point y) (R.band y) ∧
    ClearBand (R.cell a t y) (R.point x) (R.band x)

variable {R a} {s t x y z i j k : Nat}
variable (h : R.Support a) (u : R.Clear a)

include h in
theorem Support.within (hx : a.leaves x) (st : s < t) (ps : 0 < a.tree s x)
    (pt : 0 < a.tree t x) {p : Point} (p₀ : (R.cell a t x).region p) :
    (R.cell a s x).region p :=
  EH25.Geo.Cutting.flatten_hull (h.nested _ hx _ _ st ps pt) p₀

include h u in
theorem horizontal (xy : x < y) (hy : a.leaves y) (sep : a.Separates t x y) :
    Horizontal (R.cell a t x).region (R.cell a t y).region :=
  (u.vertical x y xy hy t sep).horizontal (h.own _ (Nat.le_trans (Nat.le_of_lt xy) hy) _ sep.1)
    (h.own _ hy _ (Nat.lt_trans sep.1 sep.2)) (h.left _ _ xy hy)

include h u in
theorem positions (xy : x < y) (yz : y < z) (hz : a.leaves z) (c : Compared a x y z i j k) :
    Horizontal (R.cell a i x).region (R.cell a j y).region ∧
    Horizontal (R.cell a j y).region (R.cell a k z).region ∧
    0 < a.tree i x ∧ 0 < a.tree j y ∧ 0 < a.tree k z := by
  have hy : a.leaves y := Nat.le_trans (Nat.le_of_lt yz) hz
  cases c with
  | three l r =>
    exact ⟨horizontal h u xy hy l,horizontal h u yz hz r,l.1,r.1,Nat.lt_trans r.1 r.2⟩
  | left st l _ r =>
    refine ⟨?_,horizontal h u yz hz r,l.1,r.1,Nat.lt_trans r.1 r.2⟩
    intro p q hp hq
    exact horizontal h u xy hy l p q hp (h.within hy st (Nat.lt_trans l.1 l.2) r.1 hq)
  | right st r _ l =>
    refine ⟨horizontal h u xy hy l,?_,l.1,Nat.lt_trans l.1 l.2,Nat.lt_trans r.1 r.2⟩
    intro p q hp hq
    exact horizontal h u yz hz r p q (h.within hy st r.1 (Nat.lt_trans l.1 l.2) hp) hq

include h u in
theorem turns (xy : x < y) (yz : y < z) (hz : a.leaves z) (c : Compared a x y z i j k) :
    VertexTest (dir (a.code.sign x y z))
      (lift (R.cell a i x)) (lift (R.cell a j y)) (lift (R.cell a k z)) := by
  obtain ⟨l,r,px,py,pz⟩ := positions h u xy yz hz c
  have hy : a.leaves y := Nat.le_trans (Nat.le_of_lt yz) hz
  have hx : a.leaves x := Nat.le_trans (Nat.le_of_lt xy) hy
  exact (u.lines x y z xy yz hz i j k c).angle l r
    (h.own x hx i px) (h.own y hy j py) (h.own z hz k pz) (h.sign _ _ _ xy yz hz)

end Drawing

end EH26.Geo.Words.Game.Marker

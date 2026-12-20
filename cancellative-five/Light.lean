module

public import Std

@[expose] public section

/-! Closed triple box arithmetic from the light-vertex box method, scaled by 600 D³.
Each knot stores y, b(y), c(y) in thousandths before dyadic scaling. -/
namespace CancellativeFive.Light
def D := 1000 * 2^24
structure Point where
  y : Nat
  b : Nat
  c : Nat

def knot (y b c : Nat) : Point := ⟨y*2^24,b*2^24,c*2^24⟩
def knots := [knot 0 160 40, knot 50 120 34, knot 100 80 22,
  knot 150 50 15, knot 200 20 10, knot 250 0 11, knot 400 0 0, knot 2600 0 0]
abbrev Box := Point × Point
def pieces := knots.zip knots.tail
def width (x : Box) := x.2.y - x.1.y
def mid (x : Box) : Point :=
  ⟨(x.1.y+x.2.y)/2,(x.1.b+x.2.b)/2,(x.1.c+x.2.c)/2⟩
def halves (x : Box) : List Box := [(x.1,mid x),(mid x,x.2)]
def sq (y : Nat) := (y-D + (D-y))^2
def gain (x : Point) (y z : Nat) :=
  x.b*(300*D^2+600*y*z) + 600*x.c*(sq y+sq z)
def loss (x : Point) (y z : Nat) := 400*x.b*(y+z)*D

def corner (err : Nat) (x y z : Point) : Bool :=
  let a := x.y
  let b := y.y
  let c := z.y
  decide (15*D^3 + 50*(a*b+b*c+c*a)*D + 12*err*D +
    loss x b c + loss y c a + loss z a b ≤
    25*(a+b+c)*D^2 + 150*a*b*c + gain x b c + gain y c a + gain z a b)

def low (x : Box) := 7*D*(x.1.y-D + (D-x.2.y))^2 + (D-x.2.y)^3
def high (x : Box) := (x.2.y-D)^3
def ends (x : Box) := [x.1,x.2]
def test (x y z : Box) : Bool :=
  decide (27*D^3 + 2*(high x + high y + high z) < 2*(low x + low y + low z)) ||
  (ends x).all fun a => (ends y).all fun b => (ends z).all fun c =>
    corner (width x ^ 2 + width y ^ 2 + width z ^ 2) a b c

def verify : Nat → Box → Box → Box → Bool
  | 0, x,y,z => test x y z
  | n+1,x,y,z => test x y z ||
    if width x ≥ max (width y) (width z) then
      (halves x).all fun a => verify n a y z
    else if width y ≥ width z then
      (halves y).all fun b => verify n x b z
    else (halves z).all fun c => verify n x y c

def grid := pieces.all fun x => pieces.all fun y => pieces.all fun z =>
  decide (y.1.y < x.1.y ∨ z.1.y < y.1.y) || verify 24 x y z

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem tripleGrid : grid = true := by decide +kernel
end CancellativeFive.Light

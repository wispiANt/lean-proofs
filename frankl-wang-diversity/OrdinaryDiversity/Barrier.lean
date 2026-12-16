module

public import OrdinaryDiversity.Replay

@[expose] public section

/-! Signed two-variable affine arithmetic for the polynomial tests. The two slopes refer to the same two variables throughout
a box. The last field records all domain and square root checks. -/
namespace FranklWang.Barrier

def S : Int := 1000000000000
structure A where
  c : Int
  x : Int
  y : Int
  err : Int
  ok : Bool
deriving Repr

def rad (a : A) := (a.x.natAbs : Int) + a.y.natAbs + a.err
def lo (a : A) := a.c - rad a
def hi (a : A) := a.c + rad a
def q (i : Int) := A.mk (i*S) 0 0 0 true
def raw (i : Int) := A.mk i 0 0 0 true
instance : Add A := ⟨fun a b =>
  ⟨a.c+b.c,a.x+b.x,a.y+b.y,a.err+b.err,a.ok && b.ok⟩⟩
instance : Neg A := ⟨fun a => ⟨-a.c,-a.x,-a.y,a.err,a.ok⟩⟩
instance : Sub A := ⟨fun a b => a + -b⟩
instance : Mul A := ⟨fun a b =>
  ⟨a.c*b.c/S,(a.c*b.x+a.x*b.c)/S,(a.c*b.y+a.y*b.c)/S,
    (a.c.natAbs*b.err+b.c.natAbs*a.err+rad a*rad b)/S+4,a.ok && b.ok⟩⟩
def scale (i : Int) (a : A) := A.mk (i*a.c) (i*a.x) (i*a.y) (i.natAbs*a.err) a.ok
def divN (a : A) (i : Int) := A.mk (a.c/i) (a.x/i) (a.y/i) (a.err/i+4) (a.ok && 0 < i)
def inv (a : A) : A :=
  let z := S*S
  let d := a.c*a.c
  ⟨z/a.c, -z*a.x/d, -z*a.y/d,
    z*(a.err*lo a+rad a*rad a)/(d*lo a)+4, a.ok && 0 < lo a⟩
instance : Div A := ⟨fun a b => a * inv b⟩
def sq (a : A) := a*a

def rt (x : Int) : Nat := Replay.newton (x*S).toNat 60 256000000000000
def bracket (x : Int) (a : Nat) : Bool := 0 ≤ x &&
  a*a ≤ (x*S).toNat && (x*S).toNat < (a+1)*(a+1)
def root (a : A) : A :=
  let v : Int := rt a.c
  let k := max ((rt (hi a) : Int)+1-v) (v-rt (lo a))
  ⟨v,S*a.x/(2*v),S*a.y/(2*v),(a.c*S-v*v+a.err*S+k*k)/(2*v)+3,
   a.ok && 0 < lo a && 0 < v && bracket a.c (rt a.c) &&
     bracket (lo a) (rt (lo a)) && bracket (hi a) (rt (hi a))⟩
def clip (a : A) : A :=
  if hi a ≤ 0 then ⟨0,0,0,0,a.ok⟩ else if 0 ≤ lo a then a
  else ⟨hi a/2,0,0,(hi a+1)/2,a.ok⟩
def pos (a : A) := a.ok && 0 < lo a

abbrev Row := List Int × List Int
def d : Row := ([1815102440, 1534171490, 330914960, -26407040, -15939360, -1639840, 3863680, 4298240, 1381120], [12526490, 23742650, 6891240, -592760, 1709440, 1651840, 470400])
def b0 : Row := ([2375411246, 2185537147, 339749755, -104683137, -48359469, -31201421, 119537518, 221611805, 104825343], [29298660, 23394045, -5795206, 2020835, 24409973, 44970037, 22471490])
def b1 : Row := ([2486314194, 2155623945, 323728008, -95072687, 12148062, 45918169, 29105204, 2498755, -2427287], [21459827, 21610934, 3020169, 4832249, -2005524, -8462537, -4493825])
def b2 : Row := ([2551677150, 2150961525, 361876524, -84190189, -159458299, -131607865, 159658716, 266840599, 98149980], [18202984, 20259997, -14591455, -37524417, -1097086, 48758919, 28980056])
def b3 : Row := ([2593880448, 2145415296, 275436033, -143365568, 198894582, 238166476, -266991605, -421983170, -133086424], [13023541, 4957935, 4807180, 69329359, 21294732, -116990998, -81829157])
def b4 : Row := ([2620117363, 2125857044, 330119911, -14036827, -50933654, -223383059, -4321410, 259417428, 132772376], [12019405, 18303148, 16610180, -7132681, -28173924, 3529867, 14244674])
def b5 : Row := ([2641370545, 2137291531, 338648818, -120907139, -68270960, 138873331, 97602294, -180006585, -134199559], [11479945, 19992431, 5374657, -23734358, -9905406, 32185913, 21494790])
def b6 : Row := ([2658424521, 2140518815, 322438251, -114374618, -11984078, 33267597, -21093183, -13328134, 13198149], [12176603, 16810342, -4314485, -7811857, 8343634, 3630880, -3576386])
def rows := [b0,b1,b2,b3,b4,b5,b6]
def rates : List (Int × Int × Int) := [(2620343, 69430, -11756704), (2349114, 52029, -9379718), (2216761, 40784, -8666204), (2113101, 31417, -8237102), (2062362, 24165, -8052607), (2024028, 18142, -7937553)]

def horner (t u : A) : List Int → A × A
  | [] => (q 0,q 0)
  | [a] => (raw (100*a), q 0)
  | a::as =>
    let (x,v) := horner t u as
    (x*t+raw (100*a), v*u+scale 8 x)

def poly (r : Row) (p e : A) :=
  let t := scale 8 p-q 3
  let u := t+scale 8 e
  let (x,v) := horner t u r.1
  let (y,w) := horner t u r.2
  (x+scale 200 e*y, v+scale 200 e*w)

def edge (i r : Nat) (e : A) :=
  let a : Int := [600,740,810,850,880,900,915][i]?.getD 0
  let b : Int := [0,700,1050,1250,1400,1500,1575][i]?.getD 0
  raw (a*100000000) - scale r (raw (b*100000000)) * e

def half := raw 500000000000
def cubic (i : Nat) (p e : A) :=
  let (a,h,j) := rates[i]?.getD (0,0,0)
  let u := raw (a*1000000)
  let v := raw (h*1000000)
  let w := raw (j*1000000)
  let z := scale 2 p-q 1
  ((p-half)*(u+divN (v*z) 2+divN (w*z*z) 3),u+v*(z+e)+w*(sq (z+e)+divN (sq e) 3))

def G (s e L mu v : A) : A :=
  let o := q 1
  let a := scale 2 e
  let b := scale 3 e
  let c := scale 4 e
  let R := s*(s-e)*(s-a)/((o-s)*(o-s-e)*(o-c))
  let A3 := R*(o-v)*(o-v-e)*(o-v-a)/(v*(v-e)*(v-a))
  let D := (o-s-a)*(o-s-b)-(s-a)*(s-b)
  let E := sq ((o-c)/(o-v-a))*A3
  let tau := (o-v)*(o-v-e)/(v*(v-e))
  let factor := (o-a)/(s-e)*v*(o-s)/((o-v)*s)
  let den := scale 2 (o-v)*((o-a)/(v-e)-root (E*factor))
  let num := o+tau-root (sq (tau-o)+E*(inv L+mu-o))
  let val := num/den
  { val with ok := val.ok && pos num && pos D && pos ((v-b)*D-(s-b)*(o-v-b)*(o-c)) }

def growth (i r : Nat) (p e : A) : Bool :=
  let o := q 1
  let s := divN (o-scale r e) 4
  let L := s*(s-e)/((o-e)*(o-scale 2 e))
  let mu := (o-s)*(o-s-e)/(s*(s-e))
  let f := G s e (edge i r e) mu
  pos ((p*f p+(o-p-e)*f (p+e))/((o-e)*(o-L/edge (i+1) r e))-(cubic i p e).2)

def row (i : Nat) := rows[i]?.getD d
def cut (i : Nat) : Int := if i = 6 then 500000000000 else 425000000000+5000000000*i

def start (r : Nat) (_ e : A) : Bool :=
  let o := q 1
  let s := divN (o-scale r e) 4
  let L := s*(s-e)/((o-e)*(o-scale 2 e))
  pos (L-edge 0 r e) && pos (L-(poly d s e).1) && pos (L-(poly b0 s e).1) &&
   [1,2,3,4,5,6].all fun i =>
     let a := edge i r e
     pos (a-L) && pos (a-edge (i-1) r e) && pos (a-(poly (row i) s e).1)

def finish (i : Nat) (t e : A) : Bool :=
  let p := raw (cut i)+t*e
  [half,half-divN e 2].all fun h =>
    if i = 6 then pos ((poly b6 h e).1-h) else
    pos ((poly (row i) p e).1+(cubic i h e).1-(cubic i p e).1-h)

/-- Index 7 denotes the deletion polynomial. -/
def shadow (i : Nat) (p e : A) : Bool :=
  let o := q 1
  let M := if i = 7 then o-e else o
  let (low,diff) := poly d p e
  let (x,f) := if i = 7 then (low,diff) else poly (row i) p e
  let B := x+e*f
  let P := p/M
  let u := (p+e)/M
  let a := scale 2 e
  let b := scale 3 e
  let c := scale 4 e
  let sig := (o-e/M)*(o-a/M)*(o-b/M)
  let T := (p-e)*(p-a)*(q 3-scale 2 p-scale 6 e)/((o-a)*(o-b)*(o-c))
  let D := p*(p-e)*(p-a)*(q 4-scale 3 p-scale 7 e)/((o-e)*(o-a)*(o-b)*(o-c))
  let H := if i = 7 then (T-x)/(o-P) else clip ((x-low)/P)
  let W := (p*p-e*e)/(p*M)
  let ik := e*(M-a)*(M-b)*(M-p-e)/(M*M*p*(p-e))
  let z := o-u*f*e/B
  let rho := root (o-ik/sq z)
  let V := f*M*(p+e)/p*x/(x+(o-u)*f*e)
  let Z := H+V*e/M
  let E := (M-p-e)*(M-p-a)*sq (x/p)+(p-e)*(scale 3 M-p-c)/(p*(M-p))*x*(o-x)
  let left := E+sig*V*V*e/M-M*W*f*x/B
  let mass := V/rho
  let j := mass.c/Z.c
  (i != 7 || (pos (low-D) && pos (T-low))) &&
   [x,o-x,f,scale 2 x-B,B,o-B,z,rho,V].all pos &&
   pos (M*W*(scale 2 x/B-o)-a*sig*V*(inv rho+u)/P) &&
   (pos (left-scale 2 sig*Z*V/(o+rho)) ||
     (pos Z && 0 ≤ j && pos (left-sig*(scale j (sq Z)+sq (mass-scale j Z)))))

structure Rect where
  l : Int
  h : Int
  a : Int
  b : Int

def test (f : A → A → Bool) (r : Rect) :=
  f ⟨(r.l+r.h)/2,(r.h-r.l+1)/2,0,0,true⟩ ⟨(r.a+r.b)/2,0,(r.b-r.a+1)/2,0,true⟩

def halves (r : Rect) : Rect × Rect :=
  if r.h-r.l > (r.b-r.a)*3 then
    let mid := (r.l+r.h)/2
    ({r with h := mid},{r with l := mid})
  else
    let mid := (r.a+r.b)/2
    ({r with b := mid},{r with a := mid})

inductive Tree where
  | leaf
  | fork (left right : Tree)

def verify (f : A → A → Bool) : Tree → Rect → Bool
  | .leaf, r => test f r
  | .fork x y, r => verify f x (halves r).1 && verify f y (halves r).2

end FranklWang.Barrier

namespace FranklWang.Barrier

theorem joinBoxes {f : A → A → Bool} {x y : Tree} {r : Rect}
    (a : verify f x (halves r).1 = true) (b : verify f y (halves r).2 = true) :
    verify f (.fork x y) r = true := by
  rw [verify,a,b]
  rfl

end FranklWang.Barrier

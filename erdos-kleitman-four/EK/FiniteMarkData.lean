module

public import Std

@[expose] public section

/-! Integer branch checks for the two-mark estimates.
All inputs have denominator S. The last two fields are *squared* coefficients,
so the test needs no square-root rounding. -/
namespace EK.Finite.Mark

def S : Nat := 1099511627776000 -- 1000 * 2^40
structure Params where
  p : Nat
  g : Nat
  z : Nat
  A : Nat
  C : Nat
  B2 : Nat
  D2 : Nat

/-- Sufficient condition for sqrt(x) + sqrt(y) < r. -/
def below (x y r : Nat) : Bool :=
  let t := r*r-x-y
  decide (4*x*y < t*t)

/-- In fixed point, v is scaled by 4*S^4. In the final comparison the linear
terms and the two radicals use a shared denominator 2*S^4. -/
def leaf (t : Params) (a b c d : Nat) : Bool :=
  let gap := t.p-t.g
  if 20*gap*S*S < a*(21*S*(S-d)+20*t.p*d) then true else
  let x := (5*(a*(3*S*(S-d)+2*t.p*d)-2*gap*S*S))/(6*a*S)
  let v := (S-a)*(3*(S-c)*(2*S*S-3*a*(S-d))-4*S*S*x)
  let u := 4*(S-a)*S*S*x
  if 3*(S-a)*(S-c)*(2*S*S-3*a*(S-d)) < u then true else
  let m := S*S*S*S - 3*t.A*b*(S-c)*S
  let e := t.B2*v*S*S*S
  let f := t.D2*(S-a)*t.z*d*S*S*S*S
  below e 0 (m-t.z*d*S*S) || below e f (m-t.C*t.z*b*d)

def tree (t : Params) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a,b,c,d => leaf t a b c d
  | dep+1, a,b,c,d =>
    if leaf t a b c d then true
    else if d-c < 4*(b-a) then
      tree t dep a ((a+b)/2) c d && tree t dep ((a+b)/2) b c d
    else
      tree t dep a b c ((c+d)/2) && tree t dep a b ((c+d)/2) d

def run (t : Params) := tree t 36 0 (S/2) 0 S

def t0 : Params := ⟨776125854900706, 527765581332480, 1082852360688485, 1259440591816146, 1252221576078223, 42231242066851, 104274671770003⟩
def t1 : Params := ⟨776125854900706, 494780232499200, 541426180344243, 1259440591816146, 1252221576078223, 42231242066851, 104274671770003⟩
def t2 : Params := ⟨785365448411429, 516770465054720, 718048409976164, 1250543444778198, 1247522808438154, 44767379603729, 90933739820074⟩
def t3 : Params := ⟨791648371998720, 516770465054720, 614432968463059, 1245035225569883, 1243822528921600, 46423543567059, 83190990072170⟩
def t4 : Params := ⟨796198075286069, 516770465054720, 604731395276800, 1241290758726064, 1240969264098059, 47589665329640, 78141055417804⟩
def t5 : Params := ⟨799644820200728, 516770465054720, 597560667269566, 1238580292158736, 1238735502721663, 48455091573223, 74589761955281⟩
def t6 : Params := ⟨807804461223184, 538760697610240, 592044722648616, 1236527692160394, 1243822528921600, 51418847046703, 74561387417646⟩
def t7 : Params := ⟨811115135244591, 538760697610240, 578690330408422, 1231671987017924, 1234721841461968, 51588046916348, 66798494189846⟩
def t8 : Params := ⟨818036651065344, 566248488304640, 955249463847944, 1229703568900263, 1236997700727140, 53918335947689, 66103116858184⟩
def t9 : Params := ⟨821374299010530, 566248488304640, 935549367493615, 1225592244443708, 1229166102169431, 54132146381773, 59925334847370⟩
set_option Elab.async false
set_option maxHeartbeats 10000000
theorem check0 : run t0 = true := by decide +kernel
theorem check1 : run t1 = true := by decide +kernel
theorem check2 : run t2 = true := by decide +kernel
theorem check3 : run t3 = true := by decide +kernel
theorem check4 : run t4 = true := by decide +kernel
theorem check5 : run t5 = true := by decide +kernel
theorem check6 : run t6 = true := by decide +kernel
theorem check7 : run t7 = true := by decide +kernel
theorem check8 : run t8 = true := by decide +kernel
theorem check9 : run t9 = true := by decide +kernel
end EK.Finite.Mark

module


@[expose] public section

/-! Arithmetic for the interval certificates. All scales and held-label costs
are supplied as witnesses. This file checks inequalities only. -/
namespace Cascade.Scalar

def up (n d : Nat) := (n+d-1)/d
def cap (b c : Nat) := (b-c)*(b-c+1)
def tri (c : Nat) := c*(c+1)/2

-- A threshold table ends at b-c. Intermediate breakpoints may be
-- rounded down, as long as the strict pair test still holds.
def charge (b c L : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], i, v, budget =>
    decide (i ≤ c+1 ∧ v ≤ b-c ∧ up (1000000*(b-c-v)) (c+2-i) ≤ budget)
  | u::us, i, v, budget =>
    let w := up (1000000*(u-v)) (c+2-i)
    decide (i ≤ c ∧ v ≤ u ∧ u ≤ b-c ∧ (u = c ∨ u*(u-1) < i*(i-1)*L) ∧ w ≤ budget) &&
      charge b c L us (i+1) u (budget-w)

def plan (b c : Nat) : List (Nat × List Nat) → Nat → Nat → Nat → Bool
  | [], _, M, X =>
    let J := (M+1)*c*(c+1)
    decide (cap b c < J ∨ X + 2*(c+1)*(b-c) ≤ J)
  | (w,us)::ps, t, M, X =>
    let k := us.length+2
    let L := up X (k*(k-1))
    let g := up (L-(M-w)) (t-1)
    let Y := 1+(g-1)*(g-2)
    decide (w ≤ M) && charge b c L us 2 c ((w+1)*1000000-1) &&
      (decide (L ≤ M-w) || (decide (2 ≤ t ∧ Y ≤ cap b c+1) &&
        plan b c ps (t-1) (M-w) Y))

def step (a b n P c e T : Nat) (ps : List (Nat × List Nat)) : Bool :=
  let cost := P+(e+1)*(T+1)
  decide (1 ≤ c ∧ c ≤ e ∧ c+c ≤ b ∧ cost ≤ a+1 ∧ cost ≤ n ∧ e*T+P < 2*a) &&
    plan b c ps (T+1) (n-cost) (cap b c+1)

def scale := 100000

-- A z² - B z + C with A represented as U-V.
def positive (U V B C l r : Nat) : Bool :=
  decide (V*l*l+B*l ≤ U*l*l+C ∧ V*r*r+B*r ≤ U*r*r+C ∧
    (U ≤ V ∨ B ≤ 2*(U-V)*l ∨ 2*(U-V)*r ≤ B ∨ B*B ≤ 4*(U-V)*C))

def depth (a q n h Z F G i start R : Nat) : Bool :=
  let S := scale
  let y := max (i+1) (n-h*(i+1))
  let u := (h+1)*(i+1)
  let loss := (h+1)*S+(u-1)*R
  decide (start*start*F*F ≤ i*(i+1)*(y-i)*S^4) &&
    (decide (Z ≤ start) || (decide (0 < G ∧ u*q ≤ a ∧ u+q ≤ a ∧ q*S*S ≤ i*R*R) &&
      positive (S*G) (F*F) (i*G*loss*S) (i*y*S^4) start Z))

def first (a b q n B T P F Z i t E num den : Nat) : Bool :=
  let S := scale
  let G := n+a-1-q*T-P
  let W := F*Z
  let K := num*S*S
  decide (q*T+P < n+a-1 ∧ Z*num ≤ S*G*den ∧ (i+1)*B ≤ a ∧ i+1+B ≤ a ∧
    E*E ≤ (q+1)*(q+2)*(n-i-1-B) ∧
    cap b i*K + i*W*(i+1)*num <
      i*n*K + W*(G+q*(T-t))*den + i*t*min W (E*S*S)*num)

end Cascade.Scalar

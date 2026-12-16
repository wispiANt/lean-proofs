module

public import Std

@[expose] public section


/-! Exact rational bounds for the local supersaturation argument on 3k+1 points. -/
namespace EK.Structure

def binom (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => binom n j * (n-j) / (j+1)

def taylor (x : Rat) := 1 - x/2 + x^2/24 - x^3/720

def atom (n k : Nat) (r : Rat) : Rat := binom n k * r^k * (1-r)^(n-k)

def term (m : Nat) (a R2 : Rat) (j : Nat) : Rat :=
  binom m (2*j) * (1-a)^(m-2*j) * (a^2*R2)^j * binom (2*j) j / 4^j

def upper (n k : Nat) (r R2 : Rat) : Rat :=
  let m := n/2
  ((List.range (m/2+1)).map (term m (2*r*(1-r)) R2)).sum / atom n k r

def checks (K : Nat) : Bool :=
  let N := 3*K+1
  let n : Rat := N
  let k : Rat := K
  let r := k/n
  let h := k/(2*k+1)
  let p := (1-r)/3
  let C := 5*h/3
  let g := h*(1-(k-1)*(k-2)/(2*k*(2*k-1)))
  let b := 1/(n*(1-C))
  let D := b/3
  let z := r+D
  let v := z*(1-z)
  let D0 := min D ((C-h)/(2*(1+h)))
  let w := D0*(C-h-(1+h)*D0)/g
  let db := (C-h-(1-2*r)*g)/(2*(1+h-g))
  let w0 := r*(1-r)-(1+h-g)/g*db^2
  let d := ((1-1/(n-1))*(C-h)/g+(1-2*r)/(n-1))*b*r/(1-b)/p
  let R2 := max ((1-117/(10*n))^2) ((27/100 : Rat)^2) + (31/100 : Rat)^2
  decide (b < 1 ∧ z < 1/2 ∧ 40*w < 9 ∧
    max ((d+1/n)/(1-1/n)) (z/(1-r)) < 2/3 ∧
    ((n-2)*w+v)/(n*p) < 2/9 ∧ 13/15 < w0/p ∧ v/p < 11/10 ∧
    608/10000 < taylor (40*w) - upper N K r R2)

set_option maxHeartbeats 25000000 in
theorem ranks : ∀ i : Fin 60, checks (i.val+4) = true := by decide +kernel

theorem constants :
    4*(22/7 : Rat)^2 < 40 ∧ -(27/100 : Rat) < taylor (44/13) ∧
    (866/1000 : Rat)^2 < 3/4 ∧ (1 : Rat)-1/6+1/120 < 842/1000 ∧
    540/1000 < taylor 1 ∧ taylor 1 < 1/2+1/24 ∧ (1/2 : Rat)+1/24 < 56/100 ∧
    (56/100 : Rat)*(44/21)-866/1000 < 31/100 ∧ (842/1000 : Rat)-540/1000 < 31/100 := by
  decide +kernel

end EK.Structure

module

public import Std

@[expose] public section

/-! Integer replay of the hundredth intervals in the rank-five moment test.
The linear and quadratic factors are multiplied directly as in the moment certificate.
All endpoints use the common denominator D = 10^8 t³. -/
namespace CancellativeFive.Replay

def linear (D S R : Nat) := D + 2*R - 3*S

def quad (D S T R U : Nat) :=
  D^2 + 40*S*T + 5*(R+U)*D - (11*(S+T)*D)/2

def check (t i k : Nat) : Bool :=
  let D := 10^8*t^3
  let S := (100*t+i)*10^6*t
  let T := (100*t+i+1)*10^6*t
  let R := (100*t+3*i)*10^6+i*k
  let U := (100*t+3*(i+1))*10^6+(i+1)*k
  let a := linear D S R
  let b := linear D T U
  let c := quad D S S R R
  let d := quad D S T R U
  let e := quad D T T U U
  let M := 48*D^3
  decide ((i+1)*10^10 ≤ k^2 ∧
    125*a*c < M ∧ 125*(2*a*d+b*c) < 3*M ∧
    125*(a*e+2*b*d) < 3*M ∧ 125*b*e < M)

def witness (i : Nat) := Nat.sqrt ((i+1)*10^10) + 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem grid15 : (List.range 428).all (fun j => check 15 (72+j) (witness (72+j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem grid16 : (List.range 250).all (fun j => check 16 (250+j) (witness (250+j))) = true := by
  decide +kernel

end CancellativeFive.Replay

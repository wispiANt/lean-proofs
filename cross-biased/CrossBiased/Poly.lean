module

public import CrossBiased.Support
public import CrossBiased.Certificate

@[expose] public section

/- Nonnegative coefficient certificates for the two bias ranges. Coefficients are
in ascending order and each multiplier is linear. -/
namespace CrossBiased.Poly
abbrev Lin := ℕ × ℕ
abbrev Coeff := List ℕ

def add : Coeff → Coeff → Coeff
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::add as bs

def scale (k : ℕ) : Coeff → Coeff
  | [] => []
  | a::as => (k*a)::scale k as

def mul (u : Lin) (F : Coeff) := add (scale u.1 F) (0::scale u.2 F)

def times (u : Lin) (F : Coeff) : ℕ → Coeff
  | 0 => F
  | n+1 => mul u (times u F n)

def horner (A B : Lin) : ℕ → (ℕ → ℕ) → Coeff
  | 0, f => [f 0]
  | n+1, f => add (scale (f 0) (times B [1] (n+1)))
      (mul A (horner A B n (fun i => f (i+1))))

def law (A B : Lin) (n : ℕ) (f : ℕ → ℕ) :=
  horner A B n (fun i => f i * Certificate.choose n i)

def weak : Coeff → Coeff → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as,b::bs => decide (a ≤ b) && weak as bs

def strict : Coeff → Coeff → Bool
  | a::as,b::bs => decide (a < b) && weak as bs
  | _,_ => false

def compare (A B : Lin) (m k r : ℕ) (U V W : Lin) :=
  let D : Lin := (m,m)
  let lhs := law A B (2*k) (fun i => i-r)
  let rhs := times D (law A B 6 (fun i => if 4 ≤ i then 1 else 0)) (2*k-6)
  strict (mul U (mul D lhs)) (mul V (mul W rhs))

def first (k : ℕ) := compare (2,0) (3,5) 5 k k (3,3) (20,20) (1,5)
def second (k : ℕ) := compare (1,0) (1,2) 2 k (k+1) (20,20) (3*k,3*k) (2,2)
def slope (k : ℕ) := if k = 3 then 5 else if k = 4 then 7 else if k = 5 then 9 else 12
def middle (k : ℕ) :=
  let c := slope k
  compare (19,16) (21,24) 40 k k (1280-24*c,1280+24*c)
    (1280+24*c,1280-24*c) (40+2*k,40+8*k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem first_checked : Certificate.allBelow (fun i => first (i+3)) 19 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem second_checked : Certificate.allBelow (fun i => second (i+3)) 19 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem middle_checked : Certificate.allBelow (fun i => middle (i+3)) 13 = true := by
  decide +kernel
end CrossBiased.Poly

module

public import Std

@[expose] public section

namespace Chet

def Q : Nat := 2^256

structure Box where
  sl : Nat
  su : Nat
  gl : Nat
  gu : Nat

def zeroBox : Box := ⟨0,0,0,0⟩

-- Entries at offsets j-1 and k-j-1 give -G_j and S_(k-j).
def sums (m k : Nat) (xs ys : List Box) : Nat → Box
  | 0 => zeroBox
  | i+1 =>
    let a := sums m k xs.tail ys.tail i
    let g := xs.headD zeroBox
    let s := ys.headD zeroBox
    let d := k-(i+1)
    let w := m*(i+1)+d
    ⟨a.sl+d*g.gl, a.su+d*g.gu, a.gl+w*s.sl*g.gl, a.gu+w*s.su*g.gu⟩

def next (m p k : Nat) (xs : List Box) : Box :=
  let a := sums m k xs.reverse xs (k-1)
  let b := (k+1)*Q*Q
  let l := m*(b+p*a.sl-(p+1)*k*Q) / ((m-k)*Q)
  let u := m*(b+(p+1)*a.su-p*k*Q) / ((m-k)*Q) + 1
  ⟨l,u,(k*l*Q-a.gu)/(m*k*Q),(k*u*Q-a.gl)/(m*k*Q)+1⟩

def check (m p k : Nat) (xs : List Box) : Nat → Bool
  | 0 => true
  | t+1 =>
    let b := next m p k xs
    0 < b.sl && 0 < b.gl && check m p (k+1) (xs ++ [b]) t

def valid (m p : Nat) : Bool :=
  let target := (m+1)*Q^m
  p^m ≤ target && target < (p+1)^m && check m p 1 [] (m-1)

end Chet

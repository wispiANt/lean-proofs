module

public import Gram.Data

@[expose] public section

namespace Six
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem weights : ∀ i, 0 < weight i := by decide +kernel
theorem coefficients : ∀ l i, 0 ≤ coeff l i := by decide +kernel

theorem positiveFactor : ∀ l i j,
    weight i * input l i j =
    mul (fun a b => factor l b a) (fun a b => coeff l a * factor l a b) i j := by
  decide +kernel
end Six

namespace Six
def add (A B : ZMat) : ZMat := fun i j => A i j + B i j
def sandwich (l : Fin 6) (X : ZMat) := mul (mul (input l) X) (input l)
def total (f : Fin 6 → ZMat) :=
  add (f 0) (add (f 1) (add (f 2) (add (f 3) (add (f 4) (f 5)))))
def unit : ZMat := diag (fun _ => 1)
def zero : ZMat := fun _ _ => 0
def draws (replace : Bool) : Nat → Nat → ZMat
  | 0, _ => unit
  | m+1, mask => total fun i =>
    if mask.testBit i.val then
      sandwich i (draws replace m (if replace then mask else mask - 2^i.val))
    else zero
end Six

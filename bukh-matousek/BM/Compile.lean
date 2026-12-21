module

public import BM.Statement
public import BM.Scale
public import EH25.SweepFuture
public import EH25.SweepOrder

@[expose] public section

/-! A scale is named either once or once per position. The order on
repeated names can depend only on labels and comparison of positions. -/
namespace BM.Compile
open Std Lean.Grind EH26.Frame.Linear EH26.Sweep.Scalar.Field BM.Scale
variable {c r : Nat}

def Inside (n : Nat) : Name c r → Prop
  | .inl _ => True
  | .inr (_,i) => i < n

structure Valid (t : Table c r) : Prop where
  irrefl : ∀ x, above t x x = false
  total : ∀ x y, x = y ∨ above t x y ∨ above t y x
  trans : ∀ x y z, above t x y → above t y z → above t x z

structure Dir (G : Type) (c r : Nat) where
  y : Fin c → List G
  b : Fin c → List G
  w : Fin r → List G

variable {G : Type} [IntModule G] [LT G]

def Dir.Sized (D : Dir G c r) (d k : Nat) :=
  (∀ i, (D.y i).length = d) ∧ (∀ i, (D.b i).length = k) ∧ (∀ j, (D.w j).length = k)

def Dir.coeff (D : Dir G c r) (p : Test) : Name c r → G
  | .inl i => p.val (D.y i) (List.replicate p.each.length (D.b i))
  | .inr (j,i) => dot (p.each[i]?.getD []) (D.w j)

def Dir.Passes (D : Dir G c r) (t : Table c r) (p : Test) : Prop :=
  (p.sign = .zero ∧ ∀ x, Inside p.each.length x → D.coeff p x = 0) ∨
  ∃ x, Inside p.each.length x ∧ D.coeff p x ≠ 0 ∧ sgn (D.coeff p x) = p.sign ∧
    ∀ y, Inside p.each.length y → above t y x → D.coeff p y = 0

def Certificate (G : Type) [IntModule G] [LT G] (c r d k : Nat) (ps : List Test) :=
  ∃ (t : Table c r) (D : Dir G c r), Valid t ∧ D.Sized d k ∧ ∀ p ∈ ps, D.Passes t p
end BM.Compile

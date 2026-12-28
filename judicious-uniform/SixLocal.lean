module

public import SixPiece
public import SixPoint
public import FiniteBlock

@[expose] public section

noncomputable section
namespace TwoColours.Six

def y (v h : ℝ) := (h-v)/(1-v)
def a6 (v : ℝ) := (4*v*(1-v))^6/tau v
def b6 (v h m : ℝ) := a6 v*v/(h*(1-v)*m)
def c6 (v h m : ℝ) := a6 v*max v (h/(3*(1-y v h)))/(h^2*(1-v)*m)

structure Local (A B : ℕ → ℝ) (v h d R m S : ℝ) : Prop where
  nn : 0 ≤ R
  cap : y v h ≤ 1/4
  price : v < h → Cells.Price 5 (v/(1-v)) (tau v) R
  suffix : R*y v h*(1-v)^2 ≤ S
  manyE : 2*c6 v h m*(y v h*(1+2*y v h)+d*(S/(1-v)^2)) ≤ 0.36
  manyL : a6 v*R*(y v h/h)^2*(11/4) ≤ 0.12
  early : ∀ j < 5, charge j (b6 v h m) (y v h) d (1-v)
    (if j=0 then 0 else S*((1-v)*y v h)^(j-1)) ≤ A j
  late : ∀ j < 5, delay j (a6 v) h R (y v h) ≤ B j

end TwoColours.Six

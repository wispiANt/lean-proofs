module

public import TailReduce
public import TailMoments

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail
open Entropy
def x {r : ℕ} (C : Clock r) (p : ℝ) := (↑(r-1:ℕ):ℝ)*eta C p
structure Uniform {r : ℕ} (C : Clock r) (m : ℝ → ℝ) (L : ℝ) : Prop where
  left : ∀ p ∈ Ioo (0:ℝ) (1/2), scaleB C m 1 p ≤ 2/(L+1) ∧
    scaleB C m 1 p * exp (x C p) ≤ 8.5/L ∧ ratio C p / C.h p ≤ 8/3 ∧
    ratio C p / C.h p * exp (x C p) ≤ 12
  right : ∀ p ∈ Ico (1/2:ℝ) 1, scaleB C m 1 p ≤ (2+9/(r:ℝ))/10 ∧
    ratio C p / C.h p ≤ 2 ∧ x C p ≤ 21/r ∧ clockRate C p * x C p ≤ 22
  rx : ∀ p ∈ Ioo (0:ℝ) 1, clockRate C p * x C p ≤ 0.357*(L+1)
  cases : ∀ p ∈ Ioo (0:ℝ) 1, clockRate C p ≤ 1.12 ∨
    (clockRate C p * (x C p)^2 ≤ 2.90 ∧ x C p ≤ 1.45)
end TwoColours.Tail

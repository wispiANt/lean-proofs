module
public import Krivine.CertSlack
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

noncomputable section
namespace Krivine.Mix
open PowerSeries

def B (t : ℝ) (k : ℕ) : ℝ :=
  if t < 9/10 then 10*(29/20)*(23/10)/41*(1/(992/1000))^k
  else 500/(1138/1000)*(1/(1138/1000))^k

def shortBudget (x y : ℝ) (c : PowerSeries ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n < 20 → |coeff (2*n+1) c| ≤
    1 / ((2*n+1).factorial:ℝ) + (1-x*y)/(Cert.denom n : ℝ)

def longBudget (x y : ℝ) (c : PowerSeries ℝ) : Prop :=
  ∀ n : ℕ, 20 ≤ n → |coeff (2*n+1) c| ≤
    1 / ((2*n+1).factorial:ℝ) + (1-x*y)*B (x*y) (2*n+1)

def L (n : ℕ) := (1:ℝ) / (Cert.denom n:ℝ) * (441/500)^(2*n+1)

end Krivine.Mix

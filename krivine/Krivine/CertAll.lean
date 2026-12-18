module
public import Krivine.CertBound
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Krivine.Cert
open PowerSeries

theorem bounds {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 19) : Bound n := by
  interval_cases n
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15
  · exact bound16
  · exact bound17
  · exact bound18
  · exact bound19

theorem finite_bound {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 19) :
    |coeff (2*n+1) c| ≤ 1 / ((2*n+1).factorial : ℝ) + (1-x*y) / (denom n : ℝ) :=
  coeff_bound hc hx hy hn (bounds hn hn')

end Krivine.Cert

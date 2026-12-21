module

public import TreeSwitchZero.ScoreFactor
public import TreeSwitchZero.EnumerationScore
public import TreeSwitchZero.ShapeSieve

@[expose] public section


/-! A cheap necessary test at any chosen integer argument, applied to
the matching recurrence. This gives rejection only. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Classification Visibility
open scoped Classical

theorem score_dvd (n : ℕ) (t : Shape) (h : Passes n (model t)) (x : ℤ)
    (j : Fin 10) (hj : Needed n j) : value (coeffs j) x ∣ (score x t).1 := by
  have e : ((score (X : ℤ[X]) t).1).map (algebraMap ℤ ℝ) =
      (matrix (model t)).charpoly := by
    rw [score_charpoly]
    simpa using congrArg Prod.fst (score_map (mapRingHom (algebraMap ℤ ℝ)) X t)
  have d := divisor j (score (X : ℤ[X]) t).1 x (by rw [e]; exact h j hj)
  have f : eval x (score (X : ℤ[X]) t).1 = (score x t).1 := by
    simpa using congrArg Prod.fst (score_map (evalRingHom x) X t)
  rwa [f] at d

def test (n : ℕ) (t : Shape) (x : ℤ) : Bool :=
  let a := (score x t).1
  (List.finRange 10).all fun j =>
    decide (6 * ((n+3)/2) + credit j ≤ 2*n + 28) || decide (value (coeffs j) x ∣ a)

theorem test_sound (n : ℕ) (t : Shape) (h : Passes n (model t)) (x : ℤ) :
    test n t x = true := by
  simp only [test, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro j _
  exact or_iff_not_imp_left.mpr fun e => score_dvd n t h x j (lt_of_not_ge e)

end TreeSwitchZero.Enumeration

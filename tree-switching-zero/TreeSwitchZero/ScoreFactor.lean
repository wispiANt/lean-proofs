module

public import TreeSwitchZero.VisibilityIrred
public import TreeSwitchZero.Mandatory

@[expose] public section


/-! Integer lifts of the ten factors used in the sieve. Evaluate only
after transferring divisibility back from real to integer coefficients. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Classification Visibility

def coeffs : Fin 10 → List ℤ :=
  ![[0],[-1],[1],[-2],[2],[-2,0],[-1,-1],[-1,1],[1,-2,-1],[-1,-2,1]]

theorem lift_map (j : Fin 10) :
    (intPoly (coeffs j)).map (algebraMap ℤ ℝ) = (small j).map (algebraMap ℚ ℝ) := by
  fin_cases j <;> norm_num [intPoly, coeffs, small, Polynomial.map_ofNat] <;> ring

theorem divisor (j : Fin 10) (p : ℤ[X]) (x : ℤ)
    (h : (small j).map (algebraMap ℚ ℝ) ∣ p.map (algebraMap ℤ ℝ)) :
    value (coeffs j) x ∣ p.eval x := by
  rw [← lift_map, Polynomial.map_dvd_map _ (show Function.Injective (algebraMap ℤ ℝ) from Int.cast_injective) (int_spec _).1] at h
  rw [← (int_spec _).2.2.2]
  exact _root_.map_dvd (evalRingHom x) h

end TreeSwitchZero.Enumeration

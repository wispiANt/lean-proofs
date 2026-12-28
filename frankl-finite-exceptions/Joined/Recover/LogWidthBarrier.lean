module

public import Joined.Recover.BridgeCutGeometry

@[expose] public section

open Diffuse

namespace Window.Recover

/-- The positive variance at a cut cancels with the optimum normal score
to leave the geometric mean of the two contributions to the barrier. -/
theorem normalized_cut_geometry {n j t u r σ v Z : ℝ}
    (hn : 0 < n) (hj : 0 < j) (hjn : j < n) (ht : 0 < t) (hu : 0 ≤ u)
    (hr : 0 < r) (hσ : 0 < σ) (hv : 0 < v) (hZ : 0 < Z)
    (hv₂ : v^2 = j*(1-j/n)) (hZ₂ : Z^2 = 4*t*(t+u)/(n*r^2*σ^2)) :
    let w := n*t/(2*t+u)
    let y := j*(n-w)/(w*(n-j))
    (t+u*j/n)/(r*σ*v*Z) = (Real.sqrt y+(Real.sqrt y)⁻¹)/2 ∧
      1 ≤ (t+u*j/n)/(r*σ*v*Z) := by
  dsimp only
  let A := t*(1-j/n)
  let B := (t+u)*(j/n)
  have hA : 0 < A := mul_pos ht (sub_pos.mpr ((div_lt_one hn).mpr hjn))
  have hB : 0 < B := mul_pos (ht.trans_le (le_add_of_nonneg_right hu)) (div_pos hj hn)
  have hAB : A+B=t+u*j/n := by dsimp [A,B]; ring
  have hDen : r*σ*v*Z = 2*Real.sqrt (A*B) := by
    have hsq : (r*σ*v*Z)^2 = (2*Real.sqrt (A*B))^2 := by
      rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (mul_pos hA hB).le,hv₂,hZ₂]
      dsimp [A,B]
      field_simp [hn.ne',hr.ne',hσ.ne']
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [← hAB,hDen,← cut_odds_eq hn hj hjn ht hu]
  exact ⟨(cut_standardized_ratio hA hB).1,
    (cut_standardized_ratio hA hB).2.trans_eq (cut_standardized_ratio hA hB).1.symm⟩

end Window.Recover

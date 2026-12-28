module

public import Mathlib.Algebra.Order.Chebyshev
public import Joined.Location.OneStepOrder
public import Joined.Location.RegressionOrder

@[expose] public section

namespace Window.Location

open Finset LastTools

noncomputable def weightedContraction {M : ℕ} (w : Fin (M+1) → ℝ) (g : Test (M+1)) : Test M :=
  fun X => ∑ z, w z*g (X.map z.succAboveEmb)

/-- Exact finite gain for a weighted left operation. Thus the
centered component of the weights is the only one that contributes. -/
theorem weighted_contraction_gain {M d : ℕ} (hd : 0 < d) (hdM : d ≤ M)
    (w : Fin (M+1) → ℝ) (hw : ∑ z, w z = 1) (g : Test (M+1)) :
    let p := (d:ℝ)/((M:ℝ)+1)
    Real.sqrt (2*Real.pi) *
      (expectation (slice M d) (weightedContraction w g)-expectation (slice (M+1) d) g) =
      -(p/(1-p)) * ∑ z, w z*_root_.Location.regressionCoeff univ d g z := by
  intro p
  let E := expectation (slice (M+1) d) g
  have he : E = smean (univ : Row (M+1)) d g := by
    rw [smean_eq]
    simp [E,expectation,slice]
  have hM : (0:ℝ) < (M:ℝ)+1 := by positivity
  have hCard : ((univ : Row (M+1)).card:ℝ) = (M:ℝ)+1 := by simp
  have h (z : Fin (M+1)) :
      Real.sqrt (2*Real.pi) *
        (expectation (slice M d) (fun X => g (X.map z.succAboveEmb))-E) =
        -(p/(1-p))*_root_.Location.regressionCoeff univ d g z := by
    have hh := _root_.Location.single_absence_gain (univ : Row (M+1)) d hd
      (by simp; omega) g (mem_univ z)
    rw [insertion_score_mean,he]
    simpa only [p,hCard] using hh
  have hMean : expectation (slice M d) (weightedContraction w g) =
      ∑ z, w z*expectation (slice M d) (fun X => g (X.map z.succAboveEmb)) := by
    unfold expectation weightedContraction
    simp only [← mul_div_assoc,← sum_div]
    rw [sum_comm]
    simp only [mul_sum]
  let L (z : Fin (M+1)) := expectation (slice M d) (fun X => g (X.map z.succAboveEmb))
  let Mz (z : Fin (M+1)) := _root_.Location.regressionCoeff univ d g z
  let F := √(2*Real.pi)
  change F * (expectation (slice M d) (weightedContraction w g)-E) =
    -(p/(1-p))*∑ z, w z*Mz z
  rw [hMean]
  change F*((∑ z, w z*L z)-E) = _
  calc
    _ = ∑ z, w z*(F*(L z-E)) := by
      simp only [mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,hw,one_mul]
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by
      simp_rw [show ∀ z, F*(L z-E) = -(p/(1-p))*Mz z from h,← mul_assoc]
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring

theorem weighted_contraction_mono {M d : ℕ} (w : Fin (M+1) → ℝ)
    (hw : ∀ z, 0 ≤ w z) (g f : Test (M+1)) (h : ∀ X ∈ slice (M+1) d, g X ≤ f X)
    (X : Row M) (hX : X ∈ slice M d) :
    weightedContraction w g X ≤ weightedContraction w f X := by
  unfold weightedContraction
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h _ (by rw [mem_slice,card_map,mem_slice.mp hX])) (hw z)

end Window.Location

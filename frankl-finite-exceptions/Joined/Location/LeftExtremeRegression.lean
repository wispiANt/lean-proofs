module

public import Joined.Location.EndCovariance
public import Joined.Location.LeftExtremeGain

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The left extreme-rank payment controls the regression average on an
entire end cell. -/
theorem left_extreme_regression_average {L d B i h : ℕ} (hd₀ : 0 < d)
    (hB : 0 < B) (hBL : B ≤ L) (hi : 0 < i) (hiB : i < B) (hd : d ≤ L-i)
    (hh : i ≤ h) (f : Test L) (hf : ShiftedTest (d := d) f) (cell : Fin L → ℕ)
    (hCell : ∀ x y : Fin L, cell x = cell y →
      (x ∈ initialSegment L B ↔ y ∈ initialSegment L B))
    (hμ : (d:ℝ)/L*B < 1) :
    let A := initialSegment L B
    let p := naturalRankWeight L d B
    let μ := (d:ℝ)/L*B
    let V := μ*(1-(B:ℝ)/L)
    let Y := expectation (slice L d) (cappedTest (hd.trans (Nat.sub_le _ _)) h f)-
      expectation (slice L d) f
    μ*|(∑ j ∈ A, _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell f) j)/B| ≤
      √(2*Real.pi)*(Y/(p 0*((i:ℝ)/B)))^(5/6:ℝ)*(momC 6*(V^3+V))^(1/6:ℝ) := by
  intro A p μ V Y
  have hCard : A.card = B := card_initialSegment hBL
  have hA : A.Nonempty := card_pos.mp (hCard.symm ▸ hB)
  have hdL : d < L := by omega
  have hc := end_covariance_regression hd₀ hdL A hA cell hCell f
  dsimp only at hc
  rw [hCard] at hc
  change √(2*Real.pi)*
      (smean (univ : Row L) d (fun X => f X*(prefixCount B X:ℝ))-
        smean (univ : Row L) d f*μ) =
    μ*(∑ j ∈ A, _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell f) j)/B at hc
  have h := left_extreme_end_gain hB hBL hi hiB hd hh f hf hμ
  change |smean (univ : Row L) d (fun X => f X*((prefixCount B X:ℝ)-μ))| ≤ _ at h
  have he : smean (univ : Row L) d (fun X => f X*((prefixCount B X:ℝ)-μ)) =
      smean (univ : Row L) d (fun X => f X*(prefixCount B X:ℝ))-
        smean (univ : Row L) d f*μ := by
    simp only [mul_sub,smean_sub,mul_comm _ μ,smean_mul_left]
  have hμ₀ : 0 ≤ μ := by unfold μ; positivity
  rw [he] at h
  have hc' := congrArg abs hc
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_div_assoc,abs_mul,abs_of_nonneg hμ₀] at hc'
  rw [← hc',mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end Window.Location

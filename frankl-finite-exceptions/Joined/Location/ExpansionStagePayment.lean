module

public import Joined.Location.IncreasingWeightMixture
public import Joined.Location.WeightedExpansionPath

@[expose] public section

namespace Window.Location

open Finset

/-- A weighted expansion step pays its coordinate-density pairing up
to the explicit likelihood and suffix-length factors. -/
theorem expansion_stage_payment {M d : ℕ} (hd : 0 < d) (hdM : d < M) (f : Test M)
    (hf : ShiftedTest (d := d) f) (w : Fin M → ℝ)
    (mass : ℕ → ℝ) (hMass : ∑ k ∈ range M,mass k = 1)
    (hN : ∀ k ∈ range M, 0 ≤ mass k) (q : ℕ)
    (hShort : ∀ k ∈ range M, k+1 < q → k+1 < M → mass k = 0)
    (hRep : ∀ x : Fin M, w x = ∑ k ∈ range M,
      if x ∈ (initialSegment M (M-(k+1)))ᶜ then mass k/(k+1:ℝ) else 0) :
    let p := (d:ℝ)/M
    let b := _root_.Location.regressionCoeff (univ : Row M) d f
    (1-(d:ℝ)/(M+1))*p*(1-1/((q:ℝ)+1))*(∑ z,w z*b z) ≤
      √(2*Real.pi)*(expectation (slice (M+1) d) (weightedSuffixExpansion mass f)-
        expectation (slice M d) f) := by
  intro p b
  have hb : Monotone b := fun x y hxy => shifted_regression_monotone univ f hf x y (mem_univ _) (mem_univ _) hxy
  have hC : ∑ j,b j = 0 := _root_.Location.regression_coeff_centered univ d hd (by simpa using hdM) f
  have hPay := suffix_weight_payment q b hb hC mass hN hShort
  dsimp only at hPay
  rw [← suffix_mixture_pairing w b mass hRep] at hPay
  have hPos : 0 ≤ (1-(d:ℝ)/(M+1))*p := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (by unfold p; positivity)
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (show d ≤ M+1 by omega)
  rw [mul_assoc ((1-(d:ℝ)/(M+1))*p)]
  exact (mul_le_mul_of_nonneg_left hPay hPos).trans
    (weighted_suffix_expansion_gain hd hdM mass hMass hN f hf)

end Window.Location

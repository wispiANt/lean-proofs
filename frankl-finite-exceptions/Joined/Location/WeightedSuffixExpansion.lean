module

public import Joined.Location.EndWeightMixture
public import Joined.Location.SuffixExpansionRegression

@[expose] public section

namespace Window.Location

open Finset

/-- A finite probability mixture of suffix expansions, indexed by
the length of the retained suffix minus one. -/
noncomputable def weightedSuffixExpansion {M : ℕ} (mass : ℕ → ℝ)
    (f : Test M) : Test (M+1) :=
  fun X => ∑ k ∈ range M,mass k*suffixExpansion (M-(k+1)) f X

/-- The weighted expansion pays the sum of the individual rank gains.
The divisor is the size of the suffix after expansion. -/
theorem weighted_suffix_expansion_gain {M d : ℕ} (hd₀ : 0 < d) (hd : d < M)
    (mass : ℕ → ℝ) (hMass : ∑ k ∈ range M,mass k = 1)
    (h₀ : ∀ k ∈ range M, 0 ≤ mass k) (f : Test M) (hf : ShiftedTest (d := d) f) :
    let p := (d:ℝ)/M
    let b := _root_.Location.regressionCoeff (univ : Row M) d f
    let A (k : ℕ) := (initialSegment M (M-(k+1)))ᶜ
    (1-(d:ℝ)/(M+1))*p*(∑ k ∈ range M,mass k/(k+2:ℝ)*(∑ x ∈ A k,b x)) ≤
      √(2*Real.pi)*(expectation (slice (M+1) d) (weightedSuffixExpansion mass f)-
        expectation (slice M d) f) := by
  intro p b A
  let E := expectation (slice M d) f
  let U (k : ℕ) := expectation (slice (M+1) d) (suffixExpansion (M-(k+1)) f)
  let c := √(2*Real.pi)
  have hM : expectation (slice (M+1) d) (weightedSuffixExpansion mass f) =
      ∑ k ∈ range M,mass k*U k := by
    unfold expectation weightedSuffixExpansion U
    rw [sum_comm,sum_div]
    simp only [← mul_sum,mul_div_assoc]
    rfl
  have hB (k : ℕ) (hk : k ∈ range M) :
      (1-(d:ℝ)/(M+1))*p*((∑ x ∈ A k,b x)/(k+2:ℝ)) ≤ c*(U k-E) := by
    have h := suffix_expansion_regression_gain hd₀ hd (Nat.sub_le M (k+1)) f hf
    have he : M-(M-(k+1)) = k+1 := Nat.sub_sub_self (Nat.succ_le_of_lt (mem_range.mp hk))
    dsimp only at h
    rw [he] at h
    push_cast at h
    change (1-(d:ℝ)/(M+1))/(k+1+1:ℝ)*p*(∑ x ∈ A k,b x) ≤ c*(U k-E) at h
    have he : (k:ℝ)+1+1 = (k:ℝ)+2 := by ring
    rw [he] at h
    exact (le_of_eq (show
      (1-(d:ℝ)/(M+1))*p*((∑ x ∈ A k,b x)/(k+2:ℝ)) =
        (1-(d:ℝ)/(M+1))/(k+2:ℝ)*p*(∑ x ∈ A k,b x) by ring)).trans h
  rw [hM]
  change _ ≤ c*((∑ k ∈ range M,mass k*U k)-E)
  calc
    _ = ∑ k ∈ range M,mass k*((1-(d:ℝ)/(M+1))*p*((∑ x ∈ A k,b x)/(k+2:ℝ))) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k ∈ range M,mass k*(c*(U k-E)) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hB k hk) (h₀ k hk)
    _ = ∑ k ∈ range M,(c*(mass k*U k)-mass k*(c*E)) :=
      sum_congr rfl fun k _ => by ring
    _ = _ := by rw [sum_sub_distrib,← sum_mul,hMass,one_mul,← mul_sum,← mul_sub]

end Window.Location

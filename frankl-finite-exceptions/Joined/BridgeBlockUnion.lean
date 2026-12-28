module

public import Joined.BridgeEndpointMarkov
public import Joined.BridgeTerminalIntervals

@[expose] public section

/-! The block union bound with a common estimate at each right endpoint. -/

open Finset MeasureTheory
open scoped ENNReal

namespace Diffuse

theorem bridge_terminal_block_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M r : ℕ) (hr : 0 < r) (hrM : r ≤ M) (A : ℕ → Set Ω) (B x : ℝ) (hB : 0 ≤ B)
    (hA : ∀ i < (bridgeBlockLengths r M).length,
      let j := ((bridgeBlockLengths r M).take (i+1)).sum
      μ (A i) ≤ ENNReal.ofReal (B*Real.exp (-x)*(1/(2+(min j (M-j):ℕ)/(r:ℝ))^2))) :
    μ (⋃ i ∈ range (bridgeBlockLengths r M).length, A i) ≤ ENNReal.ofReal (2*B*Real.exp (-x)) := by
  let L := bridgeBlockLengths r M
  let d (i : ℕ) := (L.take i).sum
  let W (i : ℕ) := 2+(min (d i) (M-d i):ℕ)/(r:ℝ)
  have hs (m : ℕ) (hm : m ∈ L) : r ≤ m := (bridgeBlockLengths_bounds r M hr hrM m hm).1
  have hleft (i : ℕ) (hi : i ≤ L.length) : r*i ≤ d i := by
    have h := bridgeBlockEnd_spacing L r hs 0 i (Nat.zero_le _) hi
    simpa [d] using h
  have hright (i : ℕ) (hi : i ≤ L.length) : r*(L.length-i) ≤ M-d i := by
    have h := bridgeBlockEnd_spacing L r hs i L.length hi le_rfl
    rw [List.take_length,bridgeBlockLengths_sum] at h
    exact Nat.le_sub_of_add_le' h
  have hweights := bridge_endpoint_weights M r L.length d hr hleft hright
  change (∑ i ∈ range (L.length+1), (1:ℝ)/W i^2) ≤ 2 at hweights
  rw [sum_range_succ'] at hweights
  have hsum : (∑ i ∈ range L.length, (1:ℝ)/W (i+1)^2) ≤ 2 :=
    le_trans (le_add_of_nonneg_right (by positivity)) hweights
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum (fun i hi => hA i (mem_range.mp hi))).trans ?_)
  change (∑ i ∈ range L.length, ENNReal.ofReal (B*Real.exp (-x)*(1/W (i+1)^2))) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← mul_sum]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ B*Real.exp (-x)*2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Diffuse

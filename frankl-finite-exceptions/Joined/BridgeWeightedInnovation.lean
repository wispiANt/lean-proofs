module

public import Joined.BridgeConditionalProduct
public import Joined.BridgeExponential

@[expose] public section

/-! Weighted exponential moments along an adapted path (§3.2). -/

open Finset MeasureTheory
open scoped ENNReal

namespace Diffuse

/-- Uniform conditional square tails control the weighted innovation
sum with a bound depending only on the total weight. -/
theorem bridge_weighted_innovation_exp (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (e : ℕ → ℕ) (he : Function.Injective e)
    (X : ℕ → (ℕ → ℝ) → ℝ) (v : ℕ → ℝ)
    (hm : ∀ i, Measurable (X i)) (hn : ∀ i w, 0 ≤ X i w)
    (hprev : ∀ i j, i < j → ∀ w x, X i (Function.update w (e j) x) = X i w)
    (ht : ∀ j w t, 0 ≤ t → μ (e j) {z | t < X j (Function.update w (e j) z)} ≤
      ENNReal.ofReal (2*Real.exp (-(t/2))))
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 9)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/72) (n : ℕ) (w : ℕ → ℝ) :
    (∫⋯∫⁻_((range n).image e), (fun w => ENNReal.ofReal (Real.exp (s*(∑ i ∈ range n, v i*X i w)))) ∂μ) w ≤
      ENNReal.ofReal (Real.exp (6*s*(∑ i ∈ range n, v i))) := by
  let Y (i : ℕ) (w : ℕ → ℝ) := (s*v i)*X i w
  let C (i : ℕ) := 6*(s*v i)
  have hstep (i : ℕ) (w : ℕ → ℝ) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (Y i (Function.update w (e i) x))) ∂μ (e i)) ≤
        ENNReal.ofReal (Real.exp (C i)) := by
    have hb : s*v i ≤ 1/8 := by
      exact (mul_le_mul hs' (hv i).2 (hv i).1 (by norm_num)).trans_eq (by norm_num)
    exact bridge_innovation_exp (μ (e i)) (fun x => X i (Function.update w (e i) x))
      ((hm i).comp (measurable_update w)) (fun x => hn i _) (ht i w)
      (s*v i) (mul_nonneg hs (hv i).1) hb
  have h := bridge_adapted_exp_sum_embed μ e he Y C
    (fun i => (hm i).const_mul _) (fun i j h w x => by simp [Y,hprev i j h w x])
    hstep n w
  have hY (u : ℕ → ℝ) : (∑ i ∈ range n, Y i u) = s*(∑ i ∈ range n, v i*X i u) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hC : (∑ i ∈ range n, C i) = 6*s*(∑ i ∈ range n, v i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simpa only [hY,hC] using h

end Diffuse

module

public import Joined.BridgePathInnovation

@[expose] public section

/-! Exponential moments of the actual count innovations on a path. -/

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

private theorem bridgePathInnovation_local (r : ℕ) (A : BridgeTraceEntry) (n : ℕ)
    (w v : ℕ → ℝ) (hw : ∀ i < n, w (bridgePathMidpoint r A.node i) = v (bridgePathMidpoint r A.node i))
    (j : ℕ) (hj : j < n) : bridgePathInnovation r A j w = bridgePathInnovation r A j v := by
  unfold bridgePathInnovation
  dsimp only
  split
  · rename_i hj'
    have he : bridgeCountBefore (bridgePathNodes r A.node) A.count w j =
        bridgeCountBefore (bridgePathNodes r A.node) A.count v j := by
      apply bridgeCountBefore_congr
      intro Q hQ
      obtain ⟨i,hi,hQi⟩ := List.mem_iff_getElem.mp hQ
      have hib := hi
      rw [List.length_take] at hib
      have hi' := hib.trans_le (Nat.min_le_right _ _)
      have hij := hib.trans_le (Nat.min_le_left _ _)
      have hEq : bridgePathMidpoint r A.node i = Q.midpoint := by
        rw [bridgePathMidpoint,dite_eq_left hi']
        rw [List.getElem_take] at hQi
        exact congrArg BridgeNode.midpoint hQi
      rw [← hEq]
      exact hw i (hij.trans hj)
    rw [he]
    have hm : bridgePathMidpoint r A.node j = (bridgePathNodes r A.node)[j].midpoint := by
      rw [bridgePathMidpoint,dite_eq_left hj']
    rw [BridgeNode.childCount_congr _ _ w v (by rw [← hm]; exact hw j hj)]
  · rfl

theorem bridge_path_actual_innovation_mgf (r : ℕ) (A : BridgeTraceEntry) (hk : A.count ≤ A.node.length)
    (n : ℕ) (v : ℕ → ℝ) (hv : ∀ i < n, 0 ≤ v i ∧ v i ≤ 9)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/72) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (s*(∑ i ∈ range n, v i*bridgePathInnovation r A i w)))
      ∂Measure.infinitePi gams) ≤
        ENNReal.ofReal (Real.exp (6*s*(∑ i ∈ range n, v i))) := by
  let e := bridgePathMidpoint r A.node
  let u (i : ℕ) := if i < n then v i else 0
  let X (i : ℕ) (w : ℕ → ℝ) := (s*u i)*bridgePathInnovation r A i w
  let a (i : ℕ) := 6*(s*u i)
  have hu₁ (i : ℕ) : 0 ≤ u i := by
    unfold u
    split
    · rename_i hi
      exact (hv i hi).1
    · exact le_rfl
  have hu₂ (i : ℕ) : u i ≤ 9 := by dsimp [u]; split <;> first | exact (hv _ ‹_›).2 | norm_num
  have hm (i : ℕ) : Measurable (X i) :=
    (bridgePathInnovation_measurable r A i).const_mul _
  have hp (i j : ℕ) (hij : i < j) (w : ℕ → ℝ) (x : ℝ) :
      X i (update w (e j) x) = X i w := by
    unfold X
    rw [bridgePathInnovation_update_late r A i j hij]
  have hstep (j : ℕ) (w : ℕ → ℝ) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (X j (update w (e j) x))) ∂gams (e j)) ≤
        ENNReal.ofReal (Real.exp (a j)) :=
    bridgePathInnovation_step r A hk j w (s*u j) (mul_nonneg hs (hu₁ j))
      ((mul_le_mul hs' (hu₂ j) (hu₁ j) (by norm_num)).trans_eq (by norm_num))
  have h := bridge_adapted_exp_sum_embed gams e (bridgePathMidpoint_injective r A.node)
    X a hm hp hstep n 0
  let F (w : ℕ → ℝ) := ENNReal.ofReal (Real.exp (∑ i ∈ range n, X i w))
  have hF : Measurable F := (Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ => hm i)).ennreal_ofReal
  have hloc (w z : ℕ → ℝ) (hz : ∀ i ∈ (range n).image e, w i = z i) : F w = F z := by
    unfold F
    congr 2
    apply sum_congr rfl
    intro i hi
    unfold X
    rw [bridgePathInnovation_local r A n w z
      (fun j hj => hz _ (mem_image_of_mem e (mem_range.mpr hj))) i (mem_range.mp hi)]
  have hmain := (bridge_lintegral_infinitePi gams ((range n).image e) F hF 0 hloc).trans_le h
  have hX (w : ℕ → ℝ) : (∑ i ∈ range n, X i w) = s*(∑ i ∈ range n, v i*bridgePathInnovation r A i w) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by simp [X,u,mem_range.mp hi,mul_assoc]
  have ha : (∑ i ∈ range n, a i) = 6*s*(∑ i ∈ range n, v i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by simp [a,u,mem_range.mp hi,mul_assoc]
  simpa only [F,hX,ha] using hmain

end Diffuse

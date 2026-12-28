module

public import Joined.Location.LocationMixtureBudget

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

set_option maxHeartbeats 1100000 in
/-- Theorem H forces the total capped-end gain to vanish for the
concrete homogeneous tests at any fixed admissible cell scale. -/
theorem location_end_gain_limit (H : Stmt_H) {s : Sequence}
    (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    let S := locationHomogeneous s ε
    Tendsto (fun i => S.average i (locationG0 s hs ε i)-S.average i (S.test i)) atTop (𝓝 0) := by
  intro S
  let g := locationG0 s hs ε
  let z i := (s.params i).locationZ
  let M i := maxAbs (locationReference s ε i)
  let b i := z i+M i
  let Y i := S.average i (g i)-S.average i (S.test i)
  let C := 4*(momC 4*(4+2/(ε/8)))^(1/2:ℝ)
  obtain ⟨hZ,hZ₀⟩ := location_benchmark_scale_limit hs hCase
  obtain ⟨_,_,hM,_⟩ := location_reference_properties hs hCase hf ε hε hε₁
  obtain ⟨D,hD,hMean⟩ := location_homogeneous_lower_mean hs hCase hf ε hε hε₁ K hLoc
  have hG := location_end_tests_valid hs hCase hf ε hε hε₁
  have hS := location_homogeneous_valid hs hCase hf ε hε hε₁
  have hb : Tendsto b atTop (𝓝 0) := by simpa only [b,add_zero] using hZ.add hM
  have hC : 0 ≤ C := by unfold C; apply mul_nonneg (by norm_num); exact Real.rpow_nonneg (mul_nonneg (momC_pos 4).le (by positivity)) _
  let A := 5+D+C
  have hA : 0 < A := by unfold A; linarith only [hD,hC]
  have hM₀ (i : ℕ) : 0 ≤ M i := by unfold M maxAbs; positivity
  apply homogeneous_end_gain_vanishes H S ε hε hS g
    (hG.mono fun _ hi => ⟨hi.2.1,hi.2.2.1,hi.2.2.2.1⟩)
    b hb ?_ A hA ?_ ?_
  · filter_upwards [hZ₀] with i hi
    exact add_pos_of_pos_of_nonneg hi (hM₀ i)
  · filter_upwards [hZ₀,hMean] with i hi hμ
    have hA' : D ≤ A := by unfold A; linarith only [hC]
    have hM' := hM₀ i
    have he : D*z i ≤ A*b i :=
      mul_le_mul hA' (le_add_of_nonneg_right hM') hi.le hA.le
    exact (neg_le_neg he).trans hμ
  · intro y Y' hy _
    change ∀ᶠ i in atTop, 0 ≤ y i ∧ y i ≤ Y i at hy
    let θ := selectMixture Y y
    have hTheta : ∀ᶠ i in atTop, θ i ∈ Set.Icc (0:ℝ) 1 ∧ θ i*Y i = y i := by
      filter_upwards [hy] with i hi
      have hy₀ : 0 ≤ y i := hi.1
      have hyY : y i ≤ Y i := hi.2
      rcases (hy₀.trans hyY).eq_or_lt with h|h
      · have hY : Y i = 0 := h.symm
        have hY' : y i = 0 := le_antisymm (hyY.trans_eq hY) hy₀
        simp [θ,selectMixture,hY,hY']
      · simp only [θ,selectMixture,h.ne',ite_false,Set.mem_Icc]
        exact ⟨⟨div_nonneg hy₀ h.le,(div_le_one h).2 hyY⟩,div_mul_cancel₀ _ h.ne'⟩
    have hBudget := location_mixture_budget hs hCase hf ε hε hε₁ 1 (by norm_num) θ
      (hTheta.mono fun _ h => h.1)
    filter_upwards [hBudget,hTheta,hZ₀,hy] with i hB hθi hz hyi
    change (S.mixture g θ).budget i ≤ _
    change (S.mixture g θ).budget i ≤ M i+4*1*M i+
      4*(θ i*Y i)^(3/2:ℝ)*(momC 4*(4+2/(ε/8)))^(1/2:ℝ) at hB
    rw [hθi.2] at hB
    have hB' : (S.mixture g θ).budget i ≤ 5*M i+C*(y i)^(3/2:ℝ) := by
      exact hB.trans_eq (by unfold C; ring)
    have hM' : 5*M i ≤ A*b i := by
      have h₅ : (5:ℝ) ≤ A := by unfold A; linarith only [hD,hC]
      exact mul_le_mul h₅ (le_add_of_nonneg_left hz.le) (hM₀ i) hA.le
    have hY' : C*(y i)^(3/2:ℝ) ≤ A*(y i)^(3/2:ℝ) :=
      mul_le_mul_of_nonneg_right (by unfold A; linarith only [hD]) (Real.rpow_nonneg hyi.1 _)
    exact hB'.trans ((add_le_add hM' hY').trans_eq (by ring))

end Window.Location

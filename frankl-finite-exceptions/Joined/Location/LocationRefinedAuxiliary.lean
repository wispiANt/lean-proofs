module

public import Joined.Location.LocationClippedReferenceFit
public import Joined.Location.LocationImprovedMean
public import Joined.Location.LocationPrecisionH
public import Joined.Location.LocationSecondClipBudget
public import Joined.Location.LocationUniformFit
public import Joined.Location.PrecisionSecondClipData

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

set_option maxHeartbeats 1300000 in
/-- The second clip provides an auxiliary score whose within-part
variance controls both precision estimates on the auxiliary slice. -/
theorem location_refined_auxiliary (H : Stmt_H) {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (B : ℝ), 0 < B ∧
      let S := locationClipped hs ε v
      let P i := (Split.pure (s.params i) (K i)).P
      let m i := width (auxiliaryParameters (s.params i) (locationEndSteps (s.params i) ε)) (K i)
      let V i := precisionPartVariance (m i) (s.params i).r (v i)
      let Q i := (1+(s.params i).lam*V i)/P i
      let G i := locationAuxiliaryTest s ε (K i) i
      S.Valid ε ∧ Tendsto V atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ maxAbs (v i) ≤ B/P i ∧
        (1/2:ℝ)/P i ≤ precisionPartSlope (m i) (v i) ∧ precisionPartSlope (m i) (v i) ≤ 2/P i) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
        S.average i (fun X => |G i X-S.threshold i X| *min 1 |S.V i X|) ≤ C*Q i) ∧
      (∀ δ : ℝ, 0 < δ → LittleO (fun i => S.average i (fun X => if S.V i X < -δ then G i X else 0)) Q) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, testDistance (s.params i).d (G i) (halfspaceScore (v i)) ≤
        C*√((s.params i).lam/P i)) := by
  obtain ⟨C,hC,hY⟩ := location_gain_rank_bound H hs hCase hf ε hε hε₁ K hLoc
  obtain ⟨v,B,hB,hS,hBudget,_,hV,_⟩ :=
    location_second_clip_budget H hs hCase hf ε hε hε₁ K hLoc C hC hY
  let P i := (Split.pure (s.params i) (K i)).P
  let m i := width (auxiliaryParameters (s.params i) (locationEndSteps (s.params i) ε)) (K i)
  let V i := precisionPartVariance (m i) (s.params i).r (v i)
  let Q i := (1+(s.params i).lam*V i)/P i
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => by unfold maxAbs; positivity)
      (hV.mono fun _ hi => by simpa only [div_eq_mul_inv] using hi.2.2.2.2)
      (by simpa only [P,Function.comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp hP).const_mul B)
  have hCell := hV.mono fun _ hi => hi.2.2.2.1
  have hFit := location_pullback_fit hs ε v hCell
    (location_clipped_reference_fit hs hCase hf ε hε hε₁ v hS
      (location_end_gain_limit H hs hCase hf ε hε hε₁ K hLoc))
  have hAligned := location_score_aligned_to_prefix H hs hCase hf K hLoc v
    (hV.mono fun _ hi => ⟨hi.2.1,hi.2.2.1⟩) hMax hFit
  obtain ⟨hVar,hSlope⟩ := precision_auxiliary_slope_and_variance hs hCase hLoc ε hε hε₁ v
    (hV.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) hAligned
  have hMean := location_auxiliary_improved_mean H hs hCase hf ε hε hε₁ hLoc v B hB hS hBudget
    ((hV.and hSlope).mono fun _ hi => ⟨hi.1.2.1,hi.1.2.2.2.2,hi.2.1,hi.1.2.2.2.1⟩)
  have hQge : ∀ᶠ i in atTop, 0 < P i ∧ (P i)⁻¹ ≤ Q i := by
    filter_upwards [hP.eventually_gt_atTop 0] with i hp
    have hLam : 0 ≤ (s.params i).lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    have hVar : 0 ≤ V i := precision_part_variance_nonneg _ _ _ (Nat.cast_nonneg _)
    exact ⟨hp,by rw [← one_div]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hLam hVar)) hp.le⟩
  have hQ : ∀ᶠ i in atTop, 0 < Q i := hQge.mono fun _ hi => (inv_pos.mpr hi.1).trans_le hi.2
  have hBudget' : BigO (locationClipped hs ε v).budget Q := by
    obtain ⟨A,hA,hBound⟩ := hBudget
    refine ⟨A,hA,?_⟩
    filter_upwards [hBound,hQge,hQ] with i hi hp hq
    rw [abs_of_pos hq]
    exact hi.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_pos (inv_pos.mpr hp.1)]; exact hp.2) hA.le)
  obtain ⟨hLoss,hTail⟩ := location_precision_H_bounds H hs hCase hf ε hε hε₁ hLoc v hCell hS Q hQ
    hBudget' hMean
  have hCoarse := location_auxiliary_coarse_disagreement H hs hCase hf ε hε hε₁ hLoc v B hB hS hBudget
    (hV.mono fun _ hi => ⟨hi.2.2.2.2,hi.2.2.2.1⟩)
  exact ⟨v,B,hB,hS,hVar,(hV.and hSlope).mono (fun _ hi =>
    ⟨hi.1.1,hi.1.2.1,hi.1.2.2.2.2,hi.2.1,hi.2.2⟩),hLoss,hTail,hCoarse⟩

end Window.Location

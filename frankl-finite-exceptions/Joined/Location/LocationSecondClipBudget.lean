module

public import Joined.Location.HomogeneousCorollary
public import Joined.Location.LocationClippedBudget
public import Joined.Location.LocationSecondClip

@[expose] public section

namespace Window.Location

open Filter Finset Asymptotics LastTools
open scoped Topology

/-- Under the location gain bound, the second clip gives admissible
homogeneous data with intrinsic budget O(1/P). The first application
of H at this scale uses the benchmark lower mean. -/
theorem location_second_clip_budget (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hY : ∀ᶠ i in atTop, locationGain hs ε i ≤ C₀*(s.params i).lam/(Split.pure (s.params i) (K i)).P) :
    ∃ v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ, ∃ C : ℝ, 0 < C ∧
      let S := locationClipped hs ε v
      let P i := (Split.pure (s.params i) (K i)).P
      S.Valid ε ∧ BigO S.budget (fun i => (P i)⁻¹) ∧
      BigO (fun i => |S.mu i|+S.discrepancy i) (fun i => (s.params i).lam/P i) ∧
      (∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = S.r i ∧
        (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
          cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y) ∧ maxAbs (v i) ≤ C/P i) ∧
      LittleO (fun i => (∑ x,(v i x-locationReference s ε i x)^2)/(S.r i:ℝ))
        (fun i => (P i)⁻¹) := by
  obtain ⟨v,C,hC,hV,hDiff⟩ := location_second_clip hs hCase hf ε hε hε₁ K hLoc C₀ hC₀ hY
  let P i := (Split.pure (s.params i) (K i)).P
  let Z i := (s.params i).lam/P i
  let S := locationClipped hs ε v
  let Y := locationGain hs ε
  let E i := (∑ x,(v i x-locationReference s ε i x)^2)/(S.r i:ℝ)
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hInv : Tendsto (fun i => (P i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hP
  have hZ : Tendsto Z atTop (𝓝 0) := location_lambda_div_root_rank hs hCase hLoc
  have hY₀ := location_end_gain_limit H hs hCase hf ε hε hε₁ K hLoc
  have hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => by unfold maxAbs; positivity)
      (hV.mono fun i hi => by simpa only [div_eq_mul_inv] using hi.2.2.2.2) (by
        simpa only [mul_zero] using hInv.const_mul C)
  have hE : IsLittleO atTop E (fun i => (P i)⁻¹) := IsLittleO.of_bound hDiff
  have hE₀ : Tendsto E atTop (𝓝 0) := hE.isBigO.trans_tendsto hInv
  have hV' : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = S.r i ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y) :=
    hV.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩
  have hValid := location_clipped_valid hs hCase hf ε hε hε₁ v
    (hV'.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) hMax hE₀ hY₀
  have hYNon : ∀ᶠ i in atTop, 0 ≤ Y i := by
    filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁] with i hg
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hg.2.2.1) (Nat.cast_nonneg _)
  have hYsmall : IsLittleO atTop (fun i => (Y i)^(3/2:ℝ)) (fun i => (P i)⁻¹) := by
    have hLamSmall := location_lambda_power_div_rank_power hs hCase hLoc (3/2) (1/2) (by norm_num) (by norm_num)
    refine IsLittleO.of_bound fun δ hδ => ?_
    have hδ' : 0 < δ/(C₀^(3/2:ℝ)) := by positivity
    filter_upwards [hY,hYNon,hP.eventually_gt_atTop 0,hLamSmall.eventually_lt_const hδ'] with i hy hy₀ hp ht
    let a := s.params i
    have ha : 0 ≤ a.lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    have hp' : 0 < P i := hp
    have ht' : a.lam^(3/2:ℝ)/(P i)^(1/2:ℝ) < δ/(C₀^(3/2:ℝ)) := ht
    have hy' : Y i ≤ C₀*(a.lam/P i) := by rw [← mul_div_assoc]; exact hy
    have hz : 0 ≤ a.lam/P i := div_nonneg ha hp'.le
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hy₀ _),
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp'.le)]
    refine (Real.rpow_le_rpow hy₀ hy' (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [Real.mul_rpow hC₀.le hz,Real.div_rpow ha hp'.le]
    have he : (P i)^(3/2:ℝ) = (P i)^(1/2:ℝ)*P i := by
      nth_rw 3 [← Real.rpow_one (P i)]
      rw [← Real.rpow_add hp']
      congr 1
      norm_num
    rw [he,← div_div,← mul_div_assoc,← mul_div_assoc]
    have h₀ := (lt_div_iff₀ (Real.rpow_pos_of_pos hC₀ _)).1 ht'
    have h₁ : C₀^(3/2:ℝ)*(a.lam^(3/2:ℝ)/(P i)^(1/2:ℝ)) ≤ δ := by nlinarith only [h₀]
    calc
      _ = (C₀^(3/2:ℝ)*(a.lam^(3/2:ℝ)/(P i)^(1/2:ℝ)))/P i := by ring
      _ ≤ δ/P i := div_le_div_of_nonneg_right h₁ hp'.le
      _ = _ := by rw [div_eq_mul_inv]
  have hProjectionNon i : 0 ≤ S.projection i := by
    unfold HomogeneousSequence.projection
    apply Real.sSup_nonneg
    rintro _ ⟨w,_,_,_,rfl⟩
    positivity
  let M := 4*(momC 4*(4+2/(ε/8)))^(1/2:ℝ)
  have hM : 0 ≤ M := by unfold M; have := momC_pos 4; positivity
  have hBudget : BigO S.budget (fun i => (P i)⁻¹) := by
    refine ⟨5*C+2,by positivity,?_⟩
    filter_upwards [location_clipped_budget hs hCase hf ε hε hε₁ v hV' hMax 1 zero_lt_one,
      hV,hE.bound (show (0:ℝ) < 1/16 by norm_num),
      (hYsmall.const_mul_left M).bound zero_lt_one,hP.eventually_gt_atTop 0,hYNon]
        with i hB hv hE' hY' hp hYi
    have hT : S.tau i ≤ maxAbs (v i) := by
      let t := √(((S.N i-1:ℕ):ℝ)/(S.N i:ℝ))
      have hT : t ≤ 1 := (Real.sqrt_le_sqrt
        (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le (S.N i) 1) (by positivity))).trans_eq Real.sqrt_one
      change maxAbs (fun x => t*v i x) ≤ maxAbs (v i)
      apply NNReal.coe_le_coe.mpr
      apply Finset.sup_le
      intro x _
      apply le_trans _ (le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x))
      apply Real.toNNReal_mono
      rw [abs_mul,abs_of_nonneg (by unfold t; positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) hT
    change S.budget i ≤ S.tau i+16*E i+4*1*maxAbs (v i)+
      4*(Y i)^(3/2:ℝ)*(momC 4*(4+2/(ε/8)))^(1/2:ℝ) at hB
    rw [show 4*(Y i)^(3/2:ℝ)*(momC 4*(4+2/(ε/8)))^(1/2:ℝ) = M*(Y i)^(3/2:ℝ)
      by unfold M; ring] at hB
    have hp' : 0 < P i := hp
    have hPos : 0 ≤ S.budget i := add_nonneg (by unfold HomogeneousSequence.tau maxAbs; positivity)
      (hProjectionNon i)
    rw [abs_of_nonneg hPos,abs_of_pos (inv_pos.mpr hp')]
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ E i by unfold E; positivity),
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp')] at hE'
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hM (Real.rpow_nonneg hYi _)),
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp')] at hY'
    have hh : maxAbs (v i) ≤ C*(P i)⁻¹ := by simpa only [div_eq_mul_inv] using hv.2.2.2.2
    nlinarith only [hB,hT,hE',hY',hh]
  have hBig : BigO S.budget Z := by
    obtain ⟨D,hD,hI⟩ := hBudget
    refine ⟨2*D,by positivity,?_⟩
    filter_upwards [hI,hP.eventually_gt_atTop 0,location_lam_eventually_above_two_thirds hCase] with i hi hp hl
    have hPos : 0 < Z i := div_pos ((by norm_num : (0:ℝ) < 67/100).trans_le hl) hp
    rw [abs_of_pos hPos]
    have he : (1:ℝ) ≤ 2*(s.params i).lam := by linarith only [hl]
    rw [abs_of_pos (inv_pos.mpr (show 0 < P i from hp)),← one_div] at hi
    refine hi.trans ?_
    unfold Z
    rw [← mul_div_assoc,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right he hD.le])
      (show 0 < P i from hp).le
  obtain ⟨D,hD,hLower⟩ := location_homogeneous_lower_mean hs hCase hf ε hε hε₁ K hLoc
  have hLow : ∀ᶠ i in atTop, -(3*D*|Z i|) ≤ S.mu i := by
    filter_upwards [hLower,hYNon,location_benchmark_le_lambda_per_rank hs hCase hLoc,
      hP.eventually_gt_atTop 0,location_lam_eventually_above_two_thirds hCase] with i hi hy hBench hp hl
    have hPos : 0 < Z i := div_pos ((by norm_num : (0:ℝ) < 67/100).trans_le hl) hp
    have hμ : (locationHomogeneous s ε).mu i ≤ S.mu i := by
      unfold HomogeneousSequence.mu
      apply sub_le_sub_right
      exact sub_nonneg.mp hy
    rw [abs_of_pos hPos]
    have he : (s.params i).locationZ ≤ 3*Z i := by unfold Z; rw [← mul_div_assoc]; exact hBench
    exact (neg_le_neg ((mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring))).trans (hi.trans hμ)
  have h := homogeneous_bounds_of_scale H hε S hValid Z hBig ⟨3*D,by positivity,hLow⟩
  exact ⟨v,C,hC,hValid,hBudget,h.1,hV,hDiff⟩

end Window.Location

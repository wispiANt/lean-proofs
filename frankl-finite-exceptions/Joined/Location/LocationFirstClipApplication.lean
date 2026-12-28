module

public import Joined.Location.HomogeneousCorollary
public import Joined.Location.LocationClippedBudget
public import Joined.Location.LocationFirstClip

@[expose] public section

namespace Window.Location

open Filter Finset Asymptotics LastTools
open scoped Topology

private theorem positive_power_isLittleO {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hB : ∀ᶠ i in atTop, 0 < b i) {a : ℝ} (ha : 1 < a) :
    IsLittleO atTop (fun i => (b i)^a) b := by
  have he : 0 < a-1 := sub_pos.mpr ha
  have hPow : Tendsto (fun i => (b i)^(a-1)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) (a-1) (Or.inr he.le)).tendsto.comp hb
    change Tendsto (fun i => (b i)^(a-1)) atTop (𝓝 ((0:ℝ)^(a-1))) at h
    rwa [Real.zero_rpow he.ne'] at h
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hB,hPow.eventually_lt_const hc] with i hi hPi
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hi,abs_of_pos (Real.rpow_pos_of_pos hi _),
    show a = (a-1)+1 by ring,Real.rpow_add hi,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right hPi.le hi.le

/-- The first clipped score makes the hypotheses of H hold on the
concrete capped test. Its projection is little-o of Y+z, and the
homogeneous deficit has that same little-o estimate. -/
theorem location_first_clip_application (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    ∃ v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ, ∃ (C : ℝ) (b c : ℕ → ℕ), 0 < C ∧ FirstClipCuts hs ε b c ∧
      let S := locationClipped hs ε v
      let B := firstClipBudget hs ε
      S.Valid ε ∧
      (∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
        (∑ x,(v i x)^2) = S.r i ∧
        (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
          cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y) ∧
        maxAbs (v i) ≤ C*B i ∧
        (∑ x,(v i x-locationReference s ε i x)^2)/(S.r i:ℝ) ≤ C*(B i)^(17/12:ℝ) ∧
        maxAbs (v i) ≤ 4*firstClipLevel s ε b c i) ∧
      LittleO S.projection B ∧ BigO (fun i => |S.mu i|+S.discrepancy i) B ∧
      LittleO S.deficit B := by
  obtain ⟨v,C,b,c,hC,hCuts,hV⟩ := location_first_clip H hs hCase hf ε hε hε₁ K hLoc
  obtain ⟨hB,hPos,_,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  let S := locationClipped hs ε v
  let B := firstClipBudget hs ε
  let E i := (∑ x,(v i x-locationReference s ε i x)^2)/(S.r i:ℝ)
  let Y := locationGain hs ε
  have hY : Tendsto Y atTop (𝓝 0) := location_end_gain_limit H hs hCase hf ε hε hε₁ K hLoc
  have hV' : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = S.r i ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y) :=
    hV.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩
  have hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => by unfold maxAbs; positivity)
      (hV.mono fun _ hi => hi.2.2.2.2.1) (by simpa only [mul_zero] using hB.const_mul C)
  have hE : IsLittleO atTop E B := by
    refine (IsBigO.of_bound C ?_).trans_isLittleO (first_clip_variance_scale B hB hPos)
    filter_upwards [hV,hPos] with i hi hBi
    have hb₀ : 0 < B i := hBi
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ E i by unfold E; positivity),
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hb₀.le _)]
    exact hi.2.2.2.2.2.1
  have hE₀ : Tendsto E atTop (𝓝 0) := hE.isBigO.trans_tendsto hB
  have hValid := location_clipped_valid hs hCase hf ε hε hε₁ v
    (hV'.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) hMax hE₀ hY
  have hY₀ : ∀ᶠ i in atTop, 0 ≤ Y i ∧ Y i ≤ B i := by
    filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁,
      (location_benchmark_scale_limit hs hCase).2] with i hg hz
    refine ⟨?_,le_add_of_nonneg_right hz.le⟩
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hg.2.2.1) (Nat.cast_nonneg _)
  have hYsmall : IsLittleO atTop (fun i => (Y i)^(3/2:ℝ)) B := by
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO (positive_power_isLittleO hB hPos (a := 3/2) (by norm_num))
    filter_upwards [hY₀,hPos] with i hi hb
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hi.1 _),
      abs_of_nonneg (Real.rpow_nonneg hb.le _),one_mul] using
      Real.rpow_le_rpow hi.1 hi.2 (by norm_num : (0:ℝ) ≤ 3/2)
  have hNon i : 0 ≤ S.projection i := by
    unfold HomogeneousSequence.projection
    apply Real.sSup_nonneg
    rintro _ ⟨w,_,_,_,rfl⟩
    positivity
  let M := 4*(momC 4*(4+2/(ε/8)))^(1/2:ℝ)
  have hM : 0 ≤ M := by unfold M; have := momC_pos 4; positivity
  have hProj : LittleO S.projection B := by
    intro δ hδ
    let e := δ/(12*C)
    have he : 0 < e := by unfold e; positivity
    have hTail := (hYsmall.const_mul_left M).bound (show 0 < δ/3 by positivity)
    have hClip := (hE.const_mul_left 16).bound (show 0 < δ/3 by positivity)
    have hBudget := location_clipped_budget hs hCase hf ε hε hε₁ v hV' hMax e he
    filter_upwards [hBudget,hV,hPos,hTail,hClip,hY₀] with i hBi hVi hp hTi hEi hYi
    have hP : S.projection i ≤ 16*E i+4*e*maxAbs (v i)+M*(Y i)^(3/2:ℝ) := by
      change S.tau i+S.projection i ≤ _ at hBi
      rw [show 4*(Y i)^(3/2:ℝ)*(momC 4*(4+2/(ε/8)))^(1/2:ℝ) = M*(Y i)^(3/2:ℝ)
        by unfold M; ring] at hBi
      linarith only [hBi]
    have hBound : 4*e*maxAbs (v i) ≤ (δ/3)*B i := by
      refine (mul_le_mul_of_nonneg_left hVi.2.2.2.2.1 (by positivity)).trans_eq ?_
      have he' : 4*e*C = δ/3 := by unfold e; field_simp; ring
      rw [← mul_assoc,he']
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hM (Real.rpow_nonneg hYi.1 _)),
      Real.norm_eq_abs,abs_of_pos hp] at hTi
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 16*E i by unfold E; positivity),
      Real.norm_eq_abs,abs_of_pos hp] at hEi
    rw [abs_of_nonneg (hNon i),abs_of_pos hp]
    linarith only [hP,hBound,hTi,hEi]
  have hBudget : BigO S.budget B := by
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hV,hPos,hProj 1 zero_lt_one] with i hi hp hPi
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
    have hB₀ : 0 ≤ S.budget i := add_nonneg (by unfold HomogeneousSequence.tau maxAbs; positivity) (hNon i)
    rw [abs_of_nonneg hB₀,abs_of_pos hp]
    rw [abs_of_nonneg (hNon i),abs_of_pos hp,one_mul] at hPi
    change S.tau i+S.projection i ≤ _
    linarith only [hT,hPi,hi.2.2.2.2.1]
  obtain ⟨D,hD,hLower⟩ := location_homogeneous_lower_mean hs hCase hf ε hε hε₁ K hLoc
  have hLow : ∀ᶠ i in atTop, -(D*|B i|) ≤ S.mu i := by
    filter_upwards [hLower,hPos,hY₀] with i hl hp hy
    rw [abs_of_pos hp]
    have hz : (s.params i).locationZ ≤ B i := le_add_of_nonneg_left hy.1
    have hμ : (locationHomogeneous s ε).mu i ≤ S.mu i := by
      unfold HomogeneousSequence.mu
      apply sub_le_sub_right
      exact sub_nonneg.mp hy.1
    exact (neg_le_neg (mul_le_mul_of_nonneg_left hz hD.le)).trans (hl.trans hμ)
  have h := homogeneous_bounds_of_scale H hε S hValid B hBudget ⟨D,hD,hLow⟩
  exact ⟨v,C,b,c,hC,hCuts,hValid,hV,hProj,h.1,h.2.2.1⟩

end Window.Location

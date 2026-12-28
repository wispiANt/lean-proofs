module

public import Joined.Location.LocationBaselineLower
public import Joined.Location.LocationClippedReferenceFit
public import Joined.Location.LocationGainClosure
public import Joined.Location.LocationSecondClipBudget

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The initial end spend and the baseline weighted path both lie
within the full gain budget. The lower bound includes both payments. -/
theorem location_initial_and_baseline_lower (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (C : ℝ) (hC : 0 < C)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r ∧ maxAbs (v i) ≤ C*firstClipBudget hs ε i ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y))
    (hS : (locationClipped hs ε v).Valid ε) (b : ℕ → ℕ) (σ : Bool)
    (hb : ∀ᶠ j in atTop, let a := s.params j; let L := a.r*a.d
      let T := (firstClipBudget hs ε j)^(-(1/4):ℝ)
      let S := (locationStripWidth a (b j) σ:ℝ)/a.r
      0 < b j ∧ b j < L ∧ T/2 ≤ S ∧ S ≤ 2*T ∧
      (∀ x y : Fin L, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y →
        (x ∈ initialSegment L (b j) ↔ y ∈ initialSegment L (b j)))) :
    ∀ δ > 0, ∀ᶠ j in atTop, paymentCubic (s.params j).r (v j)+
      (ε/128)*|locationStripMean s ε j (b j) σ|-δ*firstClipBudget hs ε j ≤
      √(2*Real.pi)*locationGain hs ε j := by
  let B j := locationStripWidth (s.params j) (b j) σ
  let g := locationSpendSeed s hs ε B σ
  let c := √(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨hA,hA₀,_,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  have hY : Tendsto (locationGain hs ε) atTop (𝓝 0) := location_end_gain_limit H hs hCase hf ε hε hε₁ K hLoc
  have hY₀ : ∀ᶠ j in atTop, 0 ≤ locationGain hs ε j := by
    filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁] with j hj
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hj.2.2.1) (Nat.cast_nonneg _)
  have hV₀ : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => by unfold maxAbs; positivity)
      (hV.mono fun _ hi => hi.2.2.2.1) (by simpa only [mul_zero] using hA.const_mul C)
  obtain ⟨_,hGeo⟩ := location_spend_geometry H hs hCase hf ε hε hε₁ K hLoc b σ
    (hb.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have hB : ∀ᶠ j in atTop, locationExtremeSteps (s.params j) ε ≤ B j ∧ B j ≤ (s.params j).n := by
    filter_upwards [hGeo] with j hj
    exact ⟨by have h := hj.2.2.2.1; change 2*locationExtremeSteps (s.params j) ε ≤ B j at h; omega,
      hj.2.2.1.le⟩
  obtain ⟨hg,hCap,hClose,hCap₀⟩ := location_spend_seed_properties hs hCase hf ε hε hε₁ B σ hB hY
  have hFitF := location_pullback_fit hs ε v (hV.mono fun _ hi => hi.2.2.2.2)
    (location_clipped_reference_fit hs hCase hf ε hε hε₁ v hS hY)
  have hFit : Tendsto (fun i => testDistance (s.params i).d (g i)
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => by unfold testDistance expectation; positivity) _
      (by simpa only [add_zero] using hClose.add hFitF)
    exact .of_forall fun i => test_distance_triangle (g i) (familyTest (s.family i)) _
  have hPay := location_baseline_weighted_payment hs hCase ε hε hε₁ g hg v C hC
    hV hV₀ hFit hY₀ hCap₀ hA₀
  have hSpend := location_spend_lower H hs hCase hf ε hε hε₁ K hLoc b σ hb
  intro δ hδ
  filter_upwards [hPay (δ/2) (by positivity),hSpend (δ/(2*c)) (by positivity),hCap] with j hp hs' hj
  change ε/(128*c)*|locationStripMean s ε j (b j) σ|-δ/(2*c)*firstClipBudget hs ε j ≤
    expectation (slice (s.params j).n (s.params j).d) (locationSpentTest s hs ε j (B j) σ)-
      expectation (slice (s.params j).n (s.params j).d) (familyTest (s.family j)) at hs'
  rw [← hj.1] at hs'
  have hP := mul_le_mul_of_nonneg_left hs' hc.le
  have he : c*(ε/(128*c)*|locationStripMean s ε j (b j) σ|-
      δ/(2*c)*firstClipBudget hs ε j) =
      (ε/128)*|locationStripMean s ε j (b j) σ|-(δ/2)*firstClipBudget hs ε j := by
    field_simp
  change c*(ε/(128*c)*|locationStripMean s ε j (b j) σ|-δ/(2*c)*firstClipBudget hs ε j) ≤ _ at hP
  rw [he] at hP
  have hU := mul_le_mul_of_nonneg_left hj.2.2.2 hc.le
  rw [mul_add] at hU
  change paymentCubic (s.params j).r (v j)-δ/2*firstClipBudget hs ε j ≤
    c*pathCapGain hs j (locationRemainingSteps (s.params j) ε) (min_le_right _ _) (g j) at hp
  change _ ≤ c*locationGain hs ε j
  linarith only [hp,hP,hU]

/-- The complete first-clip payment argument gives the concrete gain
bound at the benchmark scale, for each fixed admissible cell size. -/
theorem location_gain_benchmark_bound (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    BigO (locationGain hs ε) (fun j => (s.params j).locationZ) := by
  let c := √(2*Real.pi)
  let κ := ε/128
  have hc : 0 < c := by unfold c; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨v,C,b,b',hC,hCuts,hValid,hV,_,_,hDef⟩ :=
    location_first_clip_application H hs hCase hf ε hε hε₁ K hLoc
  let B := firstClipBudget hs ε
  let A := firstClipLevel s ε b b'
  let Q j := paymentCubic (s.params j).r (v j)
  have hV' : ∀ᶠ j in atTop, Monotone (v j) ∧ (∑ x,v j x) = 0 ∧
      (∑ x,(v j x)^2) = (s.params j).r ∧ maxAbs (v j) ≤ C*B j ∧
      (∀ x y, cellIndex (locationCellWidth (s.params j) ε) x =
        cellIndex (locationCellWidth (s.params j) ε) y → v j x = v j y) :=
    hV.mono fun _ hj => ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.2.1,hj.2.2.2.1⟩
  obtain ⟨_,hP,_,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  apply location_gain_of_clip_balance c κ (14/3) hc hκ (by norm_num) (A := A) (Q := Q)
  · filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁,
      (location_benchmark_scale_limit hs hCase).2] with j hj hz
    refine ⟨rfl,?_,hz⟩
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hj.2.2.1) (Nat.cast_nonneg _)
  · filter_upwards [hV,(parameter_growth hs).2.eventually_gt_atTop 0] with j hj hd
    let a := s.params j
    let L := a.r*a.d
    have hr : 0 < a.r := (by decide : 0 < 3).trans_le (hs.1 j).1.1
    have hMax (x : Fin L) : |v j x| ≤ 4*A j := by
      have h := le_sup (f := fun y => (|v j y|).toNNReal) (mem_univ x)
      have hv : |v j x| ≤ maxAbs (v j) := by
        unfold maxAbs
        rw [← Real.coe_toNNReal _ (abs_nonneg (v j x))]
        exact NNReal.coe_le_coe.mpr h
      exact hv.trans hj.2.2.2.2.2.2
    have h := payment_cubic_abs_le (v j) (a.r:ℝ) (4*A j) (by exact_mod_cast hr) (Nat.mul_pos hr hd)
      (by unfold A firstClipLevel; positivity) hj.2.1 hMax hj.2.2.1
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  · intro δ hδ
    have hUpper := location_first_clip_payment_upper hs hCase hf ε hε hε₁ v C hC
      (hV'.mono fun _ hi => ⟨hi.2.1,hi.2.2.1,hi.2.2.2.1⟩) hP hDef δ hδ
    filter_upwards [hUpper,location_benchmark s hs hCase K hLoc 1 zero_lt_one] with j hj hb
    change c*((expectation (slice (s.params j).n (s.params j).d) (familyTest (s.family j))-1/2)+
      locationGain hs ε j) ≤ Q j+δ*B j at hj
    rw [mul_add] at hj
    change -(1+1)*(s.params j).locationZ ≤ c*
      (expectation (slice (s.params j).n (s.params j).d) (familyTest (s.family j))-1/2) at hb
    change c*locationGain hs ε j ≤ Q j+2*(s.params j).locationZ+δ*B j
    linarith only [hj,hb]
  · intro δ hδ
    have hl := location_initial_and_baseline_lower H hs hCase hf ε hε hε₁ K hLoc v C hC hV'
      hValid b false (hCuts.mono fun _ hi =>
        ⟨hi.1,hi.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2.1⟩) δ hδ
    have hr := location_initial_and_baseline_lower H hs hCase hf ε hε hε₁ K hLoc v C hC hV'
      hValid b' true (hCuts.mono fun _ hi =>
        ⟨hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2.2⟩) δ hδ
    filter_upwards [hl,hr] with j hj hk
    change Q j+κ*A j-δ*B j ≤ _
    unfold A firstClipLevel
    rcases le_total |locationStripMean s ε j (b j) false| |locationStripMean s ε j (b' j) true| with h|h
    · rw [max_eq_right h]
      exact hk
    · rw [max_eq_left h]
      exact hj

/-- The gain bound required by the second clip follows from the
benchmark payment and the location rank scale. -/
theorem location_gain_rank_bound (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, locationGain hs ε i ≤ C*(s.params i).lam/(Split.pure (s.params i) (K i)).P := by
  obtain ⟨C,hC,h⟩ := location_gain_benchmark_bound H hs hCase hf ε hε hε₁ K hLoc
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h,(location_benchmark_scale_limit hs hCase).2,
    location_benchmark_le_lambda_per_rank hs hCase hLoc] with j hj hz hb
  have h := (le_abs_self _).trans hj
  rw [abs_of_pos hz] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb hC.le).trans_eq (by ring))

end Window.Location

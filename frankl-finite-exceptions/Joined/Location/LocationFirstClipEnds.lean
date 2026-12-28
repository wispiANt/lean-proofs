module

public import Joined.Location.LocationClippingAverages

@[expose] public section

namespace Window.Location

open Filter Finset Asymptotics
open scoped Topology

/-- The fixed-fraction end spend has uniform positive lower and upper
bounds after dividing by the sampling ratio. -/
theorem location_extreme_spend_scale {s : Sequence} (hs : s.Base) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, let a := s.params j
      ε/32 ≤ (locationExtremeSteps a ε:ℝ)/a.r ∧
      (locationExtremeSteps a ε:ℝ)/a.r ≤ ε/16 := by
  have hR : Tendsto (fun j => ((s.params j).r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  filter_upwards [hR.eventually_ge_atTop (32/ε)] with j hr
  let a := s.params j
  let k := locationExtremeSteps a ε
  have hr₀ : (0:ℝ) < a.r := (div_pos (by norm_num) hε).trans_le hr
  have he : 32 ≤ ε*(a.r:ℝ) := by
    have hf := (div_le_iff₀ hε).1 (show (32:ℝ)/ε ≤ a.r from hr)
    simpa only [mul_comm] using hf
  have h₁ : (k:ℝ) ≤ ε*(a.r:ℝ)/16 := Nat.floor_le (by positivity)
  have h₂ : ε*(a.r:ℝ)/16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨(le_div_iff₀ hr₀).2 (by linarith only [he,h₂]),
    (div_le_iff₀ hr₀).2 (by linarith only [h₁])⟩

/-- Every suitably rounded strip on the first clipping scale has
an average of order the concrete budget Y+z. -/
theorem location_first_clip_end_average (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (b : ℕ → ℕ) (σ : Bool)
    (hb : ∀ᶠ j in atTop, let a := s.params j; let L := a.r*a.d
      let q := locationCellWidth a ε
      0 < b j ∧ b j < L ∧
      ((firstClipBudget hs ε j)^(-(1/4):ℝ))/2 ≤ (locationStripWidth a (b j) σ:ℝ)/a.r ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ initialSegment L (b j) ↔ y ∈ initialSegment L (b j)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      |locationStripMean s ε j (b j) σ| ≤ C*firstClipBudget hs ε j := by
  let B₀ := firstClipBudget hs ε
  let T j := (B₀ j)^(-(1/4):ℝ)
  let S j := (locationStripWidth (s.params j) (b j) σ:ℝ)/(s.params j).r
  let e j := (locationExtremeSteps (s.params j) ε:ℝ)/(s.params j).r
  let c := √(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨_,hB,hT,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  have hS : Tendsto S atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hb,hT.eventually_ge_atTop (2*M)] with j hj ht
    have hs' : T j/2 ≤ S j := hj.2.2.1
    have ht' : 2*M ≤ T j := ht
    linarith only [ht',hs']
  have hTail := first_clip_tail_budget hB hT (hb.mono fun _ hj => hj.2.2.1)
  have he := location_extreme_spend_scale hs ε hε
  have hLik := first_clip_likelihood_error hS (ε/16)
    (he.mono fun _ hj => ⟨(by positivity : 0 ≤ ε/32).trans hj.1,hj.2⟩)
  have hN := (location_reference_properties hs hCase hf ε hε hε₁).1
    |>.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  let C := 4*c/(ε/32)+2*c
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hB,he,hLik,hN,hs.2.1.eventually_ge_atTop 8,
    (parameter_growth hs).2.eventually_gt_atTop 0,
    hS.eventually_ge_atTop 1, hTail.bound (show (0:ℝ) < 1 by norm_num),
    location_extreme_step_properties hs hCase ε hε hε₁,
    (location_benchmark_scale_limit hs hCase).2,
    location_end_tests_valid hs hCase hf ε hε hε₁]
      with j hj hBj hej hLj hNj hr hd hSj hTj hStep hz hG
  let a := s.params j
  let i := locationExtremeSteps a ε
  let B := locationStripWidth a (b j) σ
  have hr₀ : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 8).trans_le hr)
  have he₀ : 0 < e j := (by positivity : 0 < ε/32).trans_le hej.1
  have hI : 2*i ≤ B := by
    have h₁ : (i:ℝ) ≤ ε/16*(a.r:ℝ) := (div_le_iff₀ hr₀).1 hej.2
    have h₂ : (a.r:ℝ) ≤ B := by
      have h : 1 ≤ (B:ℝ)/a.r := hSj
      simpa only [one_mul] using (le_div_iff₀ hr₀).1 h
    exact_mod_cast (show (2:ℝ)*i ≤ B by
      nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hε₁ hr₀.le])
  have hW := location_stripped_reference_bound hs ε j (hf.1 j) hr hd (b j) i σ hj.1 hj.2.1
    hStep.1 hStep.2.1 hStep.2.2.1 hI hSj hNj.le hj.2.2.2 hLj
  let W := 3*√(S j)*Real.exp (-(1/8:ℝ)*(S j)^(1/3:ℝ))/S j
  have hW₀ : 0 ≤ W := by
    unfold W
    exact div_nonneg (by positivity) (zero_le_one.trans hSj)
  have hWT : W ≤ B₀ j := by
    change ‖W‖ ≤ 1*‖B₀ j‖ at hTj
    have hb₀ : 0 < B₀ j := hBj
    simpa only [Real.norm_eq_abs,abs_of_nonneg hW₀,abs_of_pos hb₀,one_mul] using hTj
  have hY : locationGain hs ε j ≤ B₀ j :=
    le_add_of_nonneg_right hz.le
  have hZ : 4*c*locationGain hs ε j/e j ≤ 4*c*B₀ j/(ε/32) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by positivity)) he₀.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hej.1
  change |locationStripMean s ε j (b j) σ| ≤ C*B₀ j
  refine hW.trans ?_
  refine (add_le_add hZ (mul_le_mul_of_nonneg_left hWT (by positivity))).trans_eq ?_
  unfold C
  ring

end Window.Location

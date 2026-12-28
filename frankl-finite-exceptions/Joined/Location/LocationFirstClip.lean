module

public import Joined.Location.ClipLimits
public import Joined.Location.EndClipLevels
public import Joined.Location.LocationFirstClipEnds

@[expose] public section

namespace Window.Location

open Filter Finset Asymptotics LastTools
open scoped Topology

/-- The first clipping intervals have whole cells at both ends. -/
def FirstClipCuts {s : Sequence} (hs : s.Base) (ε : ℝ) (b c : ℕ → ℕ) : Prop :=
    ∀ᶠ j in atTop, let a := s.params j
      let L := a.r*a.d
      let q := locationCellWidth a ε
      let t := (firstClipBudget hs ε j)^(-(1/4):ℝ)
      0 < b j ∧ b j < L ∧ 0 < c j ∧ c j < L ∧
      t/2 ≤ (b j:ℝ)/a.r ∧ (b j:ℝ)/a.r ≤ 2*t ∧
      t/2 ≤ ((L-c j:ℕ):ℝ)/a.r ∧ ((L-c j:ℕ):ℝ)/a.r ≤ 2*t ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ initialSegment L (b j) ↔ y ∈ initialSegment L (b j))) ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ initialSegment L (c j) ↔ y ∈ initialSegment L (c j)))

noncomputable def firstClipLevel (s : Sequence) (ε : ℝ) (b c : ℕ → ℕ) (i : ℕ) : ℝ :=
  max |locationStripMean s ε i (b i) false| |locationStripMean s ε i (c i) true|

/-- An actual first clip with unit energy, cell-constant scores,
and the (17/12)-power bound on the squared displacement. -/
theorem location_first_clip (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    ∃ v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ, ∃ (C : ℝ) (b c : ℕ → ℕ), 0 < C ∧ FirstClipCuts hs ε b c ∧
      ∀ᶠ i in atTop, let a := s.params i
        Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = a.r ∧
        (∀ x y, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y →
          v i x = v i y) ∧
        maxAbs (v i) ≤ C*firstClipBudget hs ε i ∧
        (∑ x,(v i x-locationReference s ε i x)^2)/(a.r:ℝ) ≤
          C*(firstClipBudget hs ε i)^(17/12:ℝ) ∧
        maxAbs (v i) ≤ 4*firstClipLevel s ε b c i := by
  classical
  let B₀ := firstClipBudget hs ε
  let T i := (B₀ i)^(-(1/4):ℝ)
  let r i := (s.params i).r
  let d i := (s.params i).d
  let L i := r i*d i
  let u i := locationReference s ε i
  obtain ⟨hB,hPos,hT,hTD⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  obtain ⟨b,c,hCuts⟩ := location_growing_end_intervals hs hCase ε hε hε₁ hT hTD
  obtain ⟨C₁,hC₁,hLeft⟩ := location_first_clip_end_average H hs hCase hf ε hε hε₁ K hLoc b false
    (hCuts.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨C₂,hC₂,hRight⟩ := location_first_clip_end_average H hs hCase hf ε hε hε₁ K hLoc c true
    (hCuts.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩)
  obtain ⟨C₃,hC₃,hRate⟩ := location_extreme_regression_bound hs hCase hf ε hε hε₁
  obtain ⟨hNorm,hU,_,_⟩ := location_reference_properties hs hCase hf ε hε hε₁
  let A := max C₁ C₂
  let B := max (2*C₃) A
  let C := max (4*A) (64*B^2)
  have hA : 0 < A := hC₁.trans_le (le_max_left _ _)
  have hBp : 0 < B := hA.trans_le (le_max_right _ _)
  have hCp : 0 < C := (mul_pos (by norm_num) hA).trans_le (le_max_left _ _)
  let Property (i : ℕ) (w : Fin (L i) → ℝ) :=
    Monotone w ∧ (∑ x,w x) = 0 ∧ (∑ x,(w x)^2) = r i ∧
    (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
      cellIndex (locationCellWidth (s.params i) ε) y → w x = w y) ∧
    maxAbs w ≤ C*B₀ i ∧
    (∑ x,(w x-u i x)^2)/(r i:ℝ) ≤ C*(B₀ i)^(17/12:ℝ) ∧
    maxAbs w ≤ 4*firstClipLevel s ε b c i
  have hLim : Tendsto (fun i => (B₀ i)^(17/12:ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) (17/12:ℝ)
      (Or.inr (by norm_num))).tendsto.comp hB
    change Tendsto (fun i => (B₀ i)^(17/12:ℝ)) atTop (𝓝 ((0:ℝ)^(17/12:ℝ))) at h
    rwa [Real.zero_rpow (by norm_num : (17/12:ℝ) ≠ 0)] at h
  have hSmall := (hLim.const_mul (16*B^2)).eventually
    (gt_mem_nhds (show (16*B^2)*0 < 1/4 by norm_num))
  have hEx : ∀ᶠ i in atTop, ∃ w : Fin (L i) → ℝ, Property i w := by
    filter_upwards [hCuts,hLeft,hRight,hRate,hU,hPos,hSmall,
      hNorm.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)),
      hB.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
      hTD.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
      hs.2.1.eventually_gt_atTop 0,(parameter_growth hs).2.eventually_gt_atTop 0,
      (location_benchmark_scale_limit hs hCase).2,
      location_end_tests_valid hs hCase hf ε hε hε₁] with i hCuts hLeft hRight hRate hU hi
        hCost hN hb₁ hWidths hr hd hz hG
    have hr₀ : (0:ℝ) < r i := by exact_mod_cast hr
    have hd₀ : (0:ℝ) < d i := by exact_mod_cast hd
    have hD : T i < (d i:ℝ)/8 := by
      have hW : T i/(d i:ℝ) < 1/8 := hWidths
      exact ((div_lt_iff₀ hd₀).1 hW).trans_eq (by ring)
    have hcL : c i < L i := hCuts.2.2.2.1
    have hBoth : ((b i+(L i-c i):ℕ):ℝ)/(r i:ℝ) ≤ 4*T i := by
      rw [Nat.cast_add,add_div]
      exact (add_le_add hCuts.2.2.2.2.2.1 hCuts.2.2.2.2.2.2.2.1).trans_eq (by ring)
    have hbc : b i ≤ c i := by
      have hGeo := ((div_le_iff₀ hr₀).1 hBoth).trans_lt
        (mul_lt_mul_of_pos_right (show 4*T i < (d i:ℝ) by linarith only [hD,hd₀]) hr₀)
      have he : (4*T i)*(r i:ℝ) < (L i:ℝ) := by
        rw [show (L i:ℝ) = (r i:ℝ)*(d i:ℝ) from Nat.cast_mul _ _,mul_comm (r i:ℝ)]
        exact mul_lt_mul_of_pos_right (by linarith only [hD,hd₀]) hr₀
      have hNat : b i+(L i-c i) < L i := by exact_mod_cast ((div_le_iff₀ hr₀).1 hBoth).trans_lt he
      omega
    let Y := locationGain hs ε i
    have hY₀ : 0 ≤ Y := by
      apply sub_nonneg.mpr
      unfold HomogeneousSequence.average expectation
      exact div_le_div_of_nonneg_right (sum_le_sum hG.2.2.1) (Nat.cast_nonneg _)
    have hYu : Y ≤ B₀ i := le_add_of_nonneg_right hz.le
    let U := firstClipLevel s ε b c i
    have hUb : U ≤ A*B₀ i := max_le
      (hLeft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hi.le))
      (hRight.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hi.le))
    let V := B*(B₀ i)^(5/6:ℝ)
    have hAB : U ≤ V := by
      have hbi : B₀ i ≤ 1 := le_of_lt (show B₀ i < 1 from hb₁)
      have he := Real.rpow_le_rpow_of_exponent_ge hi hbi (by norm_num : (5/6:ℝ) ≤ 1)
      rw [Real.rpow_one] at he
      exact hUb.trans (mul_le_mul (le_max_right _ _) he hi.le hBp.le)
    have hV (x : Fin (L i)) : |u i x| ≤ V := by
      let N := locationRegressionNorm s ε i
      have hNi : (1/2:ℝ) < N := hN
      have hN₀ : 0 < N := (by norm_num : (0:ℝ) < 1/2).trans hNi
      have hRec : 1/N ≤ 2 := (div_le_iff₀ hN₀).2 (by linarith only [hNi])
      have hMax : |locationRegression s ε i x| ≤ maxAbs (locationRegression s ε i) := by
        have hh := le_sup (f := fun y => (|locationRegression s ε i y|).toNNReal) (mem_univ x)
        simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hh
      change |(1/N)*locationRegression s ε i x| ≤ _
      rw [abs_mul,abs_of_pos (div_pos zero_lt_one hN₀)]
      calc
        _ ≤ 2*(C₃*Y^(5/6:ℝ)) := mul_le_mul hRec (hMax.trans hRate) (abs_nonneg _) (by norm_num)
        _ ≤ V := by
          rw [← mul_assoc]
          exact mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow hY₀ hYu (by norm_num)) (Real.rpow_nonneg hY₀ _) hBp.le
    have hl : |partMean (initialSegment (L i) (b i)) (u i)| ≤ U := by
      have he : partMean (initialSegment (L i) (b i)) (u i) = locationStripMean s ε i (b i) false := by
        change (∑ x ∈ initialSegment (L i) (b i),u i x)/
          ((initialSegment (L i) (b i)).card:ℝ) = (∑ x ∈ initialSegment (L i) (b i),u i x)/(b i:ℝ)
        rw [card_initialSegment (show b i ≤ L i from hCuts.2.1.le)]
      rw [he]
      exact le_max_left _ _
    have hc : |partMean (initialSegment (L i) (c i))ᶜ (u i)| ≤ U := by
      have he : partMean (initialSegment (L i) (c i))ᶜ (u i) = locationStripMean s ε i (c i) true := by
        change (∑ x ∈ (initialSegment (L i) (c i))ᶜ,u i x)/
          (((initialSegment (L i) (c i))ᶜ).card:ℝ) =
            (∑ x ∈ (initialSegment (L i) (c i))ᶜ,u i x)/((L i-c i:ℕ):ℝ)
        rw [card_compl,Fintype.card_fin,card_initialSegment hcL.le]
      rw [he]
      exact le_max_right _ _
    let p := 1/(r i:ℝ)
    let D := p*((b i+(L i-c i):ℕ):ℝ)*(2*V)^2
    have hDb : D ≤ (16*B^2)*(B₀ i)^(17/12:ℝ) := by
      have hBoth' : p*((b i+(L i-c i):ℕ):ℝ) ≤ 4*T i := by rw [one_div_mul_eq_div]; exact hBoth
      refine (mul_le_mul_of_nonneg_right hBoth' (sq_nonneg _)).trans_eq ?_
      change 4*(B₀ i)^(-(1/4):ℝ)*(2*(B*(B₀ i)^(5/6:ℝ)))^2 = _
      rw [mul_pow,mul_pow,show ((B₀ i)^(5/6:ℝ))^2 = (B₀ i)^(5/6*(2:ℝ)) from
        by rw [Real.rpow_mul (show 0 ≤ B₀ i from hi.le),Real.rpow_ofNat]]
      calc
        _ = (16*B^2)*((B₀ i)^(-(1/4):ℝ)*(B₀ i)^(5/6*(2:ℝ))) := by ring
        _ = _ := by
          rw [← Real.rpow_add (show 0 < B₀ i from hi),
            show (-(1/4):ℝ)+5/6*2 = 17/12 by norm_num]
    have hDc : D ≤ 1/4 := hDb.trans hCost.le
    have hUnit : p*∑ x, (u i x)^2 = 1 := by
      have hU₂ : (∑ x,(u i x)^2) = r i := hU.2.2.1
      rw [hU₂]
      exact one_div_mul_cancel hr₀.ne'
    obtain ⟨w,hM,hCenter,hNorm,hMax,hE,hConst⟩ :=
      clip_between_end_means hCuts.1 hbc hcL (u i) hU.1 hU.2.1 p U V
        (div_pos zero_lt_one hr₀) hUnit hAB hV hl hc hDc
    have hMaxReal : maxAbs w ≤ 4*U := by
      have hU₀ : 0 ≤ U := (abs_nonneg _).trans (le_max_left _ _)
      unfold maxAbs
      rw [← Real.coe_toNNReal (4*U) (mul_nonneg (by norm_num) hU₀)]
      apply NNReal.coe_le_coe.mpr
      exact Finset.sup_le (fun x _ => Real.toNNReal_mono (hMax x))
    refine ⟨w,hM,hCenter,?_,fun x y h => hConst x y (hU.2.2.2.2 x y h),?_,?_,hMaxReal⟩
    · have he := hNorm
      rw [one_div_mul_eq_div,div_eq_iff hr₀.ne',one_mul] at he
      exact he
    · exact hMaxReal.trans ((mul_le_mul_of_nonneg_left hUb (by norm_num)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hi.le))
    · rw [← one_div_mul_eq_div]
      exact hE.trans ((mul_le_mul_of_nonneg_left hDb (by norm_num)).trans (by
        rw [← mul_assoc,show (4:ℝ)*(16*B^2) = 64*B^2 by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hi.le _)))
  let w (i : ℕ) : Fin (L i) → ℝ := if h : ∃ v, Property i v then Classical.choose h else fun _ => 0
  refine ⟨w,C,b,c,hCp,hCuts,?_⟩
  filter_upwards [hEx] with i hi
  change Property i (w i)
  simpa only [w,dite_eq_left hi] using Classical.choose_spec hi

end Window.Location

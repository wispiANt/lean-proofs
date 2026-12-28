module

public import Joined.Location.ClipLimits
public import Joined.Location.LocationClipAtEnds
public import Joined.Location.LocationSecondClipEnds

@[expose] public section

namespace Window.Location

open Filter Finset Asymptotics
open scoped Topology

/-- The second clipping construction has maximum O(1/P) and
squared displacement o(1/P), conditional on the location gain bound. -/
theorem location_second_clip {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hY : ∀ᶠ i in atTop, locationGain hs ε i ≤ C₀*(s.params i).lam/(Split.pure (s.params i) (K i)).P) :
    ∃ v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ, ∃ C : ℝ, 0 < C ∧
      (∀ᶠ i in atTop, let a := s.params i; let P := (Split.pure a (K i)).P
        Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = a.r ∧
        (∀ x y, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y →
          v i x = v i y) ∧ maxAbs (v i) ≤ C/P) ∧
      LittleO (fun i => (∑ x,(v i x-locationReference s ε i x)^2)/((s.params i).r:ℝ))
        (fun i => ((Split.pure (s.params i) (K i)).P)⁻¹) := by
  let P i := (Split.pure (s.params i) (K i)).P
  let T i := (P i)^(1/4:ℝ)
  let Z i := (s.params i).lam/P i
  let U i := T i*(Z i)^(5/3:ℝ)
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hU : IsLittleO atTop U (fun i => (P i)⁻¹) := second_clip_variance_scale hs hCase hLoc
  have hInv : Tendsto (fun i => (P i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hP
  have hU₀ : Tendsto U atTop (𝓝 0) := hU.isBigO.trans_tendsto hInv
  obtain ⟨hT,hTD⟩ := location_second_clipping_scale hs hCase hLoc
  obtain ⟨b,c,hCuts⟩ := location_growing_end_intervals hs hCase ε hε hε₁ hT hTD
  obtain ⟨C₁,hC₁,hLeft⟩ := location_second_clip_end_average hs hCase hf ε hε hε₁ K hLoc C₀ hC₀ hY b false
    (hCuts.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨C₂,hC₂,hRight⟩ := location_second_clip_end_average hs hCase hf ε hε hε₁ K hLoc C₀ hC₀ hY c true
    (hCuts.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩)
  obtain ⟨C₃,hC₃,hRate⟩ := location_extreme_regression_bound hs hCase hf ε hε hε₁
  let C := max C₁ C₂
  let D := max (2*C) (2*C₃*C₀^(5/6:ℝ))
  let A i := C/P i
  let B i := D*(Z i)^(5/6:ℝ)
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  have hD : 0 < D := (mul_pos (by norm_num) hC).trans_le (le_max_left _ _)
  let E i := ((b i+((s.params i).r*(s.params i).d-c i):ℕ):ℝ)/(s.params i).r*(2*B i)^2
  have hData : ∀ᶠ i in atTop, let a := s.params i; let L := a.r*a.d
      0 < b i ∧ b i ≤ c i ∧ c i < L ∧
      0 ≤ A i ∧ A i ≤ B i ∧ maxAbs (locationReference s ε i) ≤ B i ∧
      |locationStripMean s ε i (b i) false| ≤ A i ∧
      |locationStripMean s ε i (c i) true| ≤ A i ∧ E i ≤ (16*D^2)*U i := by
    filter_upwards [hCuts,hLeft,hRight,hRate,hY,hP.eventually_gt_atTop 0,
      hTD.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
      (location_reference_properties hs hCase hf ε hε hε₁).1.eventually
        (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)),hs.2.1.eventually_gt_atTop 0,
      (parameter_growth hs).2.eventually_gt_atTop 0,
      location_lam_eventually_above_two_thirds hCase,
      (location_lambda_div_root_rank hs hCase hLoc).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      location_end_tests_valid hs hCase hf ε hε hε₁]
      with i hCut hLeft hRight hRate hYi hp hWidths hN hr hd hLam hSmall hG
    let a := s.params i
    let L := a.r*a.d
    have hp' : 0 < P i := hp
    have hr₀ : (0:ℝ) < a.r := by exact_mod_cast hr
    have hd₀ : (0:ℝ) < a.d := by exact_mod_cast hd
    have hD' : T i < (a.d:ℝ)/8 := by
      have hW : T i/(a.d:ℝ) < 1/8 := hWidths
      exact ((div_lt_iff₀ hd₀).1 hW).trans_eq (by ring)
    have hcL : c i < L := hCut.2.2.2.1
    have hBoth : ((b i+(L-c i):ℕ):ℝ)/(a.r:ℝ) ≤ 4*T i := by
      rw [Nat.cast_add,add_div]
      exact (add_le_add hCut.2.2.2.2.2.1 hCut.2.2.2.2.2.2.2.1).trans_eq (by ring)
    have hbc : b i ≤ c i := by
      have he : (4*T i)*(a.r:ℝ) < (L:ℝ) := by
        rw [show (L:ℝ) = (a.r:ℝ)*(a.d:ℝ) from Nat.cast_mul _ _,mul_comm (a.r:ℝ)]
        exact mul_lt_mul_of_pos_right (by linarith only [hD',hd₀]) hr₀
      have hNat : b i+(L-c i) < L := by exact_mod_cast ((div_le_iff₀ hr₀).1 hBoth).trans_lt he
      omega
    have hz : 0 < Z i := div_pos ((by norm_num : (0:ℝ) < 67/100).trans_le hLam) hp'
    have hz₁ : Z i ≤ 1 := le_of_lt (show Z i < 1 from hSmall)
    have hzPow : Z i ≤ (Z i)^(5/6:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hz hz₁ (by norm_num : (5/6:ℝ) ≤ 1)
    have hA : A i ≤ B i := by
      have hZ : A i ≤ (2*C)*Z i := by
        unfold A Z
        rw [← mul_div_assoc]
        have hh : (1/2:ℝ) ≤ a.lam := (by norm_num : (1/2:ℝ) ≤ 67/100).trans hLam
        have hh' : C ≤ 2*C*a.lam :=
          (show (2*C)*(1/2:ℝ) = C by ring).symm.le.trans
            (mul_le_mul_of_nonneg_left hh (by positivity))
        exact div_le_div_of_nonneg_right hh' hp'.le
      exact hZ.trans (mul_le_mul (le_max_left _ _) hzPow hz.le hD.le)
    let Y := locationGain hs ε i
    have hY₀ : 0 ≤ Y := by
      apply sub_nonneg.mpr
      unfold HomogeneousSequence.average expectation
      exact div_le_div_of_nonneg_right (sum_le_sum hG.2.2.1) (Nat.cast_nonneg _)
    have hRef : maxAbs (locationReference s ε i) ≤ B i := by
      let N := locationRegressionNorm s ε i
      have hNi : (1/2:ℝ) < N := hN
      have hN₀ : 0 < N := (by norm_num : (0:ℝ) < 1/2).trans hNi
      have hRec : 1/N ≤ 2 := (div_le_iff₀ hN₀).2 (by linarith only [hNi])
      have hYb : Y ≤ C₀*Z i := by unfold Z; rw [← mul_div_assoc]; exact hYi
      have hPow := Real.rpow_le_rpow hY₀ hYb (by norm_num : (0:ℝ) ≤ 5/6)
      rw [Real.mul_rpow hC₀.le hz.le] at hPow
      unfold maxAbs
      rw [← Real.coe_toNNReal (B i) (mul_nonneg hD.le (Real.rpow_nonneg hz.le _))]
      apply NNReal.coe_le_coe.mpr
      apply Finset.sup_le
      intro x _
      apply Real.toNNReal_mono
      have hx : |locationRegression s ε i x| ≤ maxAbs (locationRegression s ε i) := by
        have h := le_sup (f := fun y => (|locationRegression s ε i y|).toNNReal) (mem_univ x)
        simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h
      change |(1/N)*locationRegression s ε i x| ≤ _
      rw [abs_mul,abs_of_pos (div_pos zero_lt_one hN₀)]
      calc
        _ ≤ 2*(C₃*Y^(5/6:ℝ)) := mul_le_mul hRec (hx.trans hRate) (abs_nonneg _) (by norm_num)
        _ ≤ 2*(C₃*(C₀^(5/6:ℝ)*(Z i)^(5/6:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hC₃.le) (by norm_num)
        _ ≤ B i := by
          unfold B
          rw [show 2*(C₃*(C₀^(5/6:ℝ)*(Z i)^(5/6:ℝ))) = (2*C₃*C₀^(5/6:ℝ))*(Z i)^(5/6:ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.le _)
    refine ⟨hCut.1,hbc,hcL,div_nonneg hC.le hp'.le,hA,hRef,?_,?_,?_⟩
    · exact hLeft.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp'.le)
    · exact hRight.trans (div_le_div_of_nonneg_right (le_max_right _ _) hp'.le)
    · refine (mul_le_mul_of_nonneg_right hBoth (sq_nonneg _)).trans_eq ?_
      change 4*T i*(2*(D*(Z i)^(5/6:ℝ)))^2 = _
      rw [mul_pow,mul_pow,show ((Z i)^(5/6:ℝ))^2 = (Z i)^(5/3:ℝ) by
        rw [show (5/3:ℝ) = 5/6*2 by norm_num,Real.rpow_mul hz.le,Real.rpow_ofNat]]
      unfold U
      ring
  have hEnds : ∀ᶠ i in atTop, let a := s.params i; let L := a.r*a.d
      0 < b i ∧ b i ≤ c i ∧ c i < L ∧
      0 ≤ A i ∧ A i ≤ B i ∧ maxAbs (locationReference s ε i) ≤ B i ∧
      |locationStripMean s ε i (b i) false| ≤ A i ∧
      |locationStripMean s ε i (c i) true| ≤ A i ∧ E i ≤ 1/4 := by
    filter_upwards [hData,(hU₀.const_mul (16*D^2)).eventually
      (gt_mem_nhds (show (16*D^2)*0 < 1/4 by norm_num))] with i hi hSmall
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2.trans hSmall.le⟩
  obtain ⟨v,hV⟩ := location_clip_at_ends hs hCase hf ε hε hε₁ b c A B hEnds
  refine ⟨v,4*C,by positivity,?_,?_⟩
  · filter_upwards [hV] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1.trans_eq (by unfold A; rw [mul_div_assoc])⟩
  · have h : IsBigO atTop (fun i => (∑ x,(v i x-locationReference s ε i x)^2)/((s.params i).r:ℝ)) U := by
      refine IsBigO.of_bound (64*D^2) ?_
      filter_upwards [hV,hData,hP.eventually_gt_atTop 0] with i hi hDi hp
      have hz : 0 ≤ Z i := div_nonneg ((by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i))
        (show 0 < P i from hp).le
      have hU' : 0 ≤ U i := mul_nonneg (Real.rpow_nonneg (show 0 < P i from hp).le _) (Real.rpow_nonneg hz _)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_of_nonneg hU']
      exact hi.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_left hDi.2.2.2.2.2.2.2.2 (by norm_num)).trans_eq (by ring))
    have h' := h.trans_isLittleO hU
    exact fun δ hδ => h'.bound hδ

end Window.Location

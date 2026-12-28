module

public import Joined.Location.PrecisionCentralDisagreement

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The transition variance, rather than the full score energy,
controls the improved auxiliary mean in §20.1. -/
theorem location_auxiliary_improved_mean (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (B : ℝ) (hB : 0 < B)
    (hS : (locationClipped hs ε v).Valid ε)
    (hBudget : BigO (locationClipped hs ε v).budget (fun i => ((Split.pure (s.params i) (K i)).P)⁻¹))
    (hV : ∀ᶠ i in atTop, let a := s.params i
      let b' := Split.pure (auxiliaryParameters a (locationEndSteps a ε)) (K i)
      (∑ x,v i x) = 0 ∧ maxAbs (v i) ≤ B/b'.P ∧
      (1/2:ℝ)/b'.P ≤ precisionPartSlope b'.m (v i) ∧
      (∀ x y, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y → v i x = v i y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i
      let b' := Split.pure (auxiliaryParameters a (locationEndSteps a ε)) (K i)
      let V := precisionPartVariance b'.m a.r (v i)
      1/2-C*((1+a.lam*V)/b'.P) ≤
        expectation (slice (a.r*a.d) a.d) (locationAuxiliaryTest s ε (K i) i) := by
  let h i := locationEndSteps (s.params i) ε
  let P i := (Split.pure (s.params i) (K i)).P
  let Z i := (s.params i).lam/P i
  let V i := let a := s.params i
    precisionPartVariance (width (auxiliaryParameters a (h i)) (K i)) a.r (v i)
  let E i := V i+1/(K i:ℝ)+√(√(Z i))
  have hH : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2 := by
    filter_upwards [location_end_step_properties hs hCase ε hε hε₁] with i hi
    exact ⟨hi.1,hi.2.trans (by linarith only [hε₁])⟩
  obtain ⟨D,hD,hCoarse⟩ := location_auxiliary_coarse_disagreement H hs hCase hf ε hε hε₁ hLoc v
    B hB hS hBudget (hV.mono fun _ hi => ⟨hi.2.1,hi.2.2.2⟩)
  obtain ⟨C,hC,hSign⟩ := location_auxiliary_sign_moment hs hCase hLoc hH v B hB
    (hV.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩)
  let A := C+√(10*D)
  have hA : 0 < A := add_pos_of_pos_of_nonneg hC (Real.sqrt_nonneg _)
  have hErr : ∀ᶠ i in atTop, 0 ≤ E i ∧ locationAuxiliaryRankError s ε (K i) i ≤ A*P i*E i := by
    filter_upwards [hCoarse,hSign,location_central_rank_data hs hCase hLoc 2 (by norm_num) hH,
      location_auxiliary_kernel_properties hs hCase hf ε hε hε₁ hLoc,
      (location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0] with i hCoarse hSign hData hG hK
    let a := s.params i
    let a' := auxiliaryParameters a (h i)
    let b := Split.pure a' (K i)
    let J := rankBand (locationBandRadius (K i))
    let g := locationAuxiliaryTest s ε (K i) i
    let H := halfspaceScore (v i)
    have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have hV₀ : 0 ≤ V i := precision_part_variance_nonneg _ _ _ hr.le
    have hK' : (0:ℝ) < K i := by exact_mod_cast hK
    have hp : 0 < P i := Real.sqrt_pos.mpr hK'
    have hP₂ : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hP₀ : 0 ≤ (P i)^2 := sq_nonneg _
    have hd : a'.d ≤ a'.n := by
      have hn : a.n ≤ a'.n := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
      exact ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2).trans hn
    have hRange (X : Row a'.n) (hX : X ∈ slice a'.n a'.d) : |g X-H X| ≤ 1 := by
      have hh : g X ∈ Set.Icc (0:ℝ) 1 := hG.2.1 X hX
      unfold H halfspaceScore
      split
      · exact abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
      · simpa only [sub_zero,abs_of_nonneg hh.1] using hh.2
    have hMom : ∑ j ∈ J,b.W j*(j:ℝ)^2 ≤ 10*(K i:ℝ) := by
      have h := hData.2.2.2
      change ∑ j ∈ J,b.W j*(j:ℝ)^2 ≤ (2+2*2+2^2)*(K i:ℝ) at h
      convert h using 1 <;> norm_num
    have hNon : 0 ≤ testDistance a'.d g H := by
      unfold testDistance expectation
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    have hSqrt : √((∑ j ∈ J,b.W j*(j:ℝ)^2)*testDistance a'.d g H) ≤ √(10*D)*P i*√(√(Z i)) := by
      have hu : testDistance a'.d g H ≤ D*√(Z i) := hCoarse
      have h := mul_le_mul hMom hu hNon (by positivity : (0:ℝ) ≤ 10*(K i:ℝ))
      apply (Real.sqrt_le_sqrt h).trans_eq
      rw [show (10*(K i:ℝ))*(D*√(Z i)) = (10*D)*((P i)^2*√(Z i)) by rw [hP₂]; ring,
        Real.sqrt_mul (by positivity : 0 ≤ 10*D),Real.sqrt_mul hP₀,Real.sqrt_sq hp.le]
      ring
    have hTri := precision_rank_error_triangle b hd J g H precisionRankCut hRange
    change _ ≤ (∑ j ∈ J,b.W j*|(j:ℝ)| * rankTestMean b (fun X => |H X-precisionRankCut j|) j)+_ at hTri
    have hSign' : (∑ j ∈ J,b.W j*|(j:ℝ)| *rankTestMean b (fun X => |H X-precisionRankCut j|) j) ≤
      C*P i*(V i+1/(K i:ℝ)) := hSign
    refine ⟨by unfold E; positivity, hTri.trans ((add_le_add hSign' hSqrt).trans ?_)⟩
    unfold A E
    nlinarith only [mul_nonneg (mul_nonneg hC.le hp.le) (Real.sqrt_nonneg (√(Z i))),
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg (10*D)) hp.le)
        (add_nonneg hV₀ (div_nonneg zero_le_one hK'.le))]
  obtain ⟨C,hC,hMean⟩ := location_auxiliary_mean_rate hs hCase hf ε hε hε₁ hLoc E A hA hErr
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hLam := location_lambda_div_root_rank hs hCase hLoc
  have hPow := location_lambda_power_div_rank_power hs hCase hLoc (5/4) (1/4) (by norm_num) (by norm_num)
  have hQuarter : Tendsto (fun i => (s.params i).lam*√(√(Z i))) atTop (𝓝 0) := by
    apply hPow.congr'
    filter_upwards [hP.eventually_gt_atTop 0] with i hp
    let a := s.params i
    have ha : 0 < a.lam := (by norm_num : (0:ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)
    have hp' : 0 < P i := hp
    change a.lam^(5/4:ℝ)/(P i)^(1/4:ℝ) = a.lam*√(√(a.lam/P i))
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (div_pos ha hp').le,
      show (1/2:ℝ)*(1/2) = 1/4 by norm_num,Real.div_rpow ha.le hp'.le,← mul_div_assoc]
    have he : a.lam*a.lam^(1/4:ℝ) = a.lam^(5/4:ℝ) := calc
      _ = a.lam^(1:ℝ)*a.lam^(1/4:ℝ) := congrArg (fun x : ℝ => x*a.lam^(1/4:ℝ)) (Real.rpow_one _).symm
      _ = _ := by rw [← Real.rpow_add ha]; norm_num
    rw [he]
  have hInv := tendsto_inv_atTop_zero.comp hP
  have hRank : Tendsto (fun i => (s.params i).lam/(K i:ℝ)) atTop (𝓝 0) := by
    have h := hLam.mul hInv
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hP.eventually_gt_atTop 0] with i hp
    have hP₂ : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    change (s.params i).lam/P i*(P i)⁻¹ = _
    rw [← hP₂]
    ring
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hMean,hQuarter.eventually_lt_const one_pos,hRank.eventually_lt_const one_pos,
    hP.eventually_gt_atTop 0] with i hM hSmall hRank hP
  let a := s.params i
  have hp : 0 < P i := hP
  have hV : 0 ≤ V i := precision_part_variance_nonneg _ _ _ (Nat.cast_nonneg _)
  have ha : 0 ≤ a.lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
  have he : 1+a.lam*E i ≤ 3*(1+a.lam*V i) := by
    unfold E
    change a.lam*√(√(Z i)) < 1 at hSmall
    change a.lam/(K i:ℝ) < 1 at hRank
    nlinarith only [hSmall,hRank,mul_nonneg ha hV,
      show a.lam*(V i+1/(K i:ℝ)+√(√(Z i))) =
        a.lam*V i+a.lam/(K i:ℝ)+a.lam*√(√(Z i)) by ring]
  have he' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hp.le) hC.le
  change 1/2-3*C*((1+a.lam*V i)/P i) ≤ _
  change 1/2-C*((1+a.lam*E i)/P i) ≤ _ at hM
  exact (sub_le_sub_left (he'.trans_eq (by ring)) _).trans hM

end Window.Location

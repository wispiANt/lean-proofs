module

public import Joined.Location.InsertionApproximation
public import Joined.Location.LocationPrecisionH
public import Joined.Location.PrecisionSmallBall

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- On the coarse scale, the auxiliary test has ordinary
disagreement O(sqrt(lambda/P)) with the second-clip sign. -/
theorem location_auxiliary_coarse_disagreement (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (B : ℝ) (hB : 0 < B)
    (hS : (locationClipped hs ε v).Valid ε)
    (hBudget : BigO (locationClipped hs ε v).budget (fun i => ((Split.pure (s.params i) (K i)).P)⁻¹))
    (hV : ∀ᶠ i in atTop, maxAbs (v i) ≤ B/(Split.pure (s.params i) (K i)).P ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i
      testDistance a.d (locationAuxiliaryTest s ε (K i) i) (halfspaceScore (v i)) ≤
        C*√(a.lam/(Split.pure a (K i)).P) := by
  let S := locationClipped hs ε v
  let P i := (Split.pure (s.params i) (K i)).P
  let Z i := (s.params i).lam/P i
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hZ : Tendsto Z atTop (𝓝 0) := location_lambda_div_root_rank hs hCase hLoc
  have hZ₀ : ∀ᶠ i in atTop, 0 < Z i := by
    filter_upwards [hP.eventually_gt_atTop 0] with i hi
    exact div_pos ((by norm_num : (0:ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)) hi
  have hBudget' : BigO S.budget Z := by
    obtain ⟨C,hC,hU⟩ := hBudget
    refine ⟨100*C,by positivity,?_⟩
    filter_upwards [hU,hP.eventually_gt_atTop 0,hZ₀] with i hi hp hz
    have hp' : 0 < P i := hp
    rw [abs_of_pos (inv_pos.mpr hp')] at hi
    rw [abs_of_pos hz]
    have hLam : (1/100:ℝ) ≤ (s.params i).lam := Sequence.lambda_lower hs i
    have h : (P i)⁻¹ ≤ 100*Z i := by
      rw [← one_div]
      change 1/P i ≤ 100*((s.params i).lam/P i)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hLam]) hp'.le
    exact hi.trans ((mul_le_mul_of_nonneg_left h hC.le).trans_eq (by ring))
  obtain ⟨⟨C,hC,hWeighted⟩,_⟩ := location_precision_H_bounds H hs hCase hf ε hε hε₁ hLoc
    v (hV.mono fun _ hi => hi.2) hS Z hZ₀ hBudget' (location_auxiliary_coarse_mean hs hCase hf ε hε hε₁ hLoc)
  refine ⟨C+6+8000*B,by positivity,?_⟩
  filter_upwards [hWeighted,hV,hS.2.2.1,hP.eventually_gt_atTop 0,hZ₀,hZ.eventually_lt_const one_pos,
    location_auxiliary_kernel_properties hs hCase hf ε hε hε₁ hLoc,
    (parameter_growth hs).2.eventually_gt_atTop 0] with i hw hV hScore hP hZ₀ hZ₁ hG hd
  let a := s.params i
  let L := a.r*a.d
  let g := locationAuxiliaryTest s ε (K i) i
  let τ := √(((L-1:ℕ):ℝ)/(L:ℝ))
  have hr : 2 ≤ a.r := (by decide : 2 ≤ 3).trans (hs.1 i).1.1
  have hdL : a.d < L := by unfold L; simpa only [one_mul] using
    Nat.mul_lt_mul_of_pos_right (show 1 < a.r by omega) hd
  have hL : 1 < L := (show 1 ≤ a.d from hd).trans_lt hdL
  have hL' : (0:ℝ) < L := by exact_mod_cast (zero_lt_one.trans hL)
  have hτ : 0 < τ := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (show 0 < L-1 by omega)) hL')
  have hτ₁ : τ ≤ 1 := (Real.sqrt_le_sqrt (div_le_one_of_le₀
    (by exact_mod_cast Nat.sub_le L 1) hL'.le)).trans_eq Real.sqrt_one
  have hp : 0 < P i := hP
  have hCoef (x : Fin L) : |S.coeff i x| ≤ B/P i := by
    have hh := le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x)
    have hx : |v i x| ≤ maxAbs (v i) := by
      unfold maxAbs
      rw [← Real.coe_toNNReal _ (abs_nonneg _)]
      exact NNReal.coe_le_coe.mpr hh
    change |τ*v i x| ≤ _
    rw [abs_mul,abs_of_pos hτ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ₁).trans (hx.trans hV.1)
  let t := √(Z i)
  have ht : 0 < t := Real.sqrt_pos.mpr hZ₀
  have ht₁ : t ≤ 1 := (Real.sqrt_le_sqrt hZ₁.le).trans_eq Real.sqrt_one
  have hv := homogeneous_score_small_ball_finite hr hd (S.coeff i) hScore.2.2 (B/P i)
    (div_nonneg hB.le hp.le) hCoef t ht
  have hCut := precision_disagreement_cut (slice L a.d) g (S.V i) hG.2.1 t ht ht₁
  have heH : S.threshold i = halfspaceScore (v i) := halfspace_score_pos_scale (v i) hτ
  change testDistance a.d g (S.threshold i) ≤ _ at hCut
  rw [heH] at hCut
  have hw' : S.average i (fun X => |g X-S.threshold i X| * min 1 |S.V i X|) ≤ C*Z i := hw
  have hDiv := div_le_div_of_nonneg_right hw' ht.le
  have hZT : Z i/t = t := by
    rw [← Real.sq_sqrt hZ₀.le]
    rw [pow_two,mul_div_cancel_left₀ _ ht.ne']
  rw [mul_div_assoc,hZT] at hDiv
  have hInv : 1/P i ≤ 100*t := by
    have hL : (1/100:ℝ) ≤ a.lam := Sequence.lambda_lower hs i
    have he : 1/P i ≤ 100*Z i := by
      change 1/P i ≤ 100*(a.lam/P i)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hL]) hp.le
    have htZ : Z i ≤ t := by
      rw [← Real.sq_sqrt hZ₀.le]
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
    exact he.trans (mul_le_mul_of_nonneg_left htZ (by norm_num))
  have h80 : 80*(B/P i) ≤ 8000*B*t := by
    rw [div_eq_mul_one_div,← mul_assoc]
    have h := mul_le_mul_of_nonneg_left hInv (show 0 ≤ 80*B by positivity)
    exact h.trans_eq (by ring)
  have hh : testDistance a.d g (halfspaceScore (v i)) ≤
      S.average i (fun X => |g X-S.threshold i X| *min 1 |S.V i X|)/t+
      density (slice L a.d) (fun X => |S.V i X| ≤ t) := hCut
  have hv' : density (slice L a.d) (fun X => |S.V i X| ≤ t) ≤ 6*t+80*(B/P i) := hv
  change testDistance a.d g (halfspaceScore (v i)) ≤ (C+6+8000*B)*t
  linarith only [hh,hDiv,hv',h80,show (C+6+8000*B)*t = C*t+6*t+8000*B*t by ring]

end Window.Location

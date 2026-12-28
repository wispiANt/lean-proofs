module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Window.CaseC

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem caseE_log_width {s : Sequence} (hs : s.Base) (hE : CaseE s) :
    BigO (fun i => Real.log (s.params i).W) (fun i => Real.log (s.params i).lam) := by
  have hW := (Sequence.width_tendsto hs).eventually_gt_atTop 1
  have hL := (Real.tendsto_log_atTop.comp hE.1).eventually_ge_atTop 1
  have hLpos := hE.1.eventually_gt_atTop 1
  rcases hE.2.2 with ⟨c, hc, hcB⟩ | ⟨ρ, hρ, hPow⟩
  · let A := max 1 (16 / c^2)
    have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hAL : 0 ≤ Real.log A := Real.log_nonneg (le_max_left _ _)
    have hθ := hs.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    refine ⟨Real.log A + 2, by linarith, ?_⟩
    filter_upwards [hW, hL, hLpos, hcB, hθ] with i hWi hLi hLpi hcB' hiθ
    let a := s.params i
    have hW' : 0 < a.W := zero_lt_one.trans hWi
    have hLam : 0 < a.lam := zero_lt_one.trans hLpi
    have hpar := width_parameters (hs.1 i).1 (hs.1 i).2.2.1
    have hθv : a.θ ≤ 2 * a.ϑ := by nlinarith [hpar.1, hpar.2.2.1, hiθ.le]
    have hSeq : a.Z^2 = a.Zsq := Real.sq_sqrt (Sequence.Zsq_nonneg hs i)
    have hLameq : a.W * a.ϑ = a.lam := div_mul_cancel₀ _ hpar.2.1.ne'
    have hZ : c^2 ≤ a.Zsq := hSeq ▸ pow_le_pow_left₀ hc.le hcB' 2
    have hWZ : a.W * a.Zsq ≤ 16 * a.lam^2 := by
      calc
        _ ≤ a.W * (8 * (a.lam * a.θ)) :=
          mul_le_mul_of_nonneg_left (rough_zsq_bounds (hs.1 i).1 (hs.1 i).2.2.1 hiθ.le).2 hW'.le
        _ ≤ a.W * (8 * (a.lam * (2 * a.ϑ))) := by gcongr
        _ = _ := by rw [← hLameq]; ring
    have hWA : a.W ≤ A * a.lam^2 := by
      have hw₀ : a.W ≤ 16 * a.lam^2 / c^2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr
        ((mul_le_mul_of_nonneg_left hZ hW'.le).trans hWZ)
      calc
        _ ≤ 16 * a.lam^2 / c^2 := hw₀
        _ = (16 / c^2) * a.lam^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hLW := Real.log_le_log hW' hWA
    change 1 ≤ Real.log a.lam at hLi
    rw [Real.log_mul hA.ne' (pow_ne_zero _ hLam.ne'), Real.log_pow] at hLW
    change |Real.log a.W| ≤ (Real.log A + 2) * |Real.log a.lam|
    rw [abs_of_nonneg (Real.log_nonneg hWi.le), abs_of_nonneg (Real.log_nonneg hLpi.le)]
    change Real.log a.W ≤ (Real.log A + 2) * Real.log a.lam
    calc
      _ ≤ Real.log A + (2 : ℝ) * Real.log a.lam := by exact_mod_cast hLW
      _ ≤ _ := by nlinarith only [mul_nonneg hAL (sub_nonneg.mpr hLi)]
  · refine ⟨1 / ρ, by positivity, ?_⟩
    filter_upwards [hW, hLpos, hPow] with i hWi hLi hPi
    have hl := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hWi) ρ) hPi
    rw [Real.log_rpow (zero_lt_one.trans hWi)] at hl
    rw [abs_of_nonneg (Real.log_nonneg hWi.le), abs_of_nonneg (Real.log_nonneg hLi.le)]
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hρ).mpr (by linarith)


theorem exists_nearest_width (a : Parameters) (hr : 0 < a.r) (ht : a.t < a.n)
    (w : ℝ) : ∃ K : ℕ, NearestWidth a K w := by
  let S := (Finset.range (a.n + 1)).filter fun K => width a K < a.n
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simpa [width] using ht⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image S (fun K => |(width a K : ℝ) - w|) ⟨0, h0⟩
  refine ⟨K, (Finset.mem_filter.mp hK).2, fun J hJ => ?_⟩
  have hJle : J ≤ a.n := by
    have hm : 1 * J ≤ a.r * J := Nat.mul_le_mul_right J hr
    unfold width at hJ
    omega
  exact hmin J (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hJle), hJ⟩)

private theorem nearest_width_error {a : Parameters} (hv : a.Valid) (hu : 0 ≤ a.u)
    {K : ℕ} (hK : NearestWidth a K a.w) (hϑ : a.ϑ ≤ 1) :
    |(width a K : ℝ) - a.w| ≤ a.r := by
  have ht : (0 : ℝ) < a.t := by exact_mod_cast (show 0 < a.t from hv.2.1)
  have hn : (0 : ℝ) < a.n := by
    exact_mod_cast (by have := hv.2.1; have := hv.2.2; omega : 0 < a.n)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le hv.1)
  obtain ⟨_, hϑp, _, _, _, hwN, _⟩ := width_parameters hv hu
  have hw : 0 < a.w := mul_pos hr (div_pos (div_pos ht hr) hϑp)
  have htw : (a.t : ℝ) ≤ a.w := by
    have he : a.w * a.ϑ = a.t := by unfold Parameters.w Parameters.W Parameters.lam; field_simp
    nlinarith
  let z := (a.w - a.t) / a.r
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr htw) hr.le
  let J := ⌊z⌋₊
  have hlow := (le_div_iff₀ hr).mp (Nat.floor_le hz)
  have hhigh := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one z)
  change ((J : ℝ) * a.r ≤ a.w - a.t) at hlow
  change (a.w - a.t < ((J : ℝ) + 1) * a.r) at hhigh
  have hm : (width a J : ℝ) = (a.t : ℝ) + (a.r : ℝ) * J := by simp [width]
  have hj : (width a J : ℝ) ≤ a.w := by nlinarith
  have hJ : width a J < a.n := by exact_mod_cast (show (width a J : ℝ) < a.n by linarith)
  refine (hK.2 J hJ).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hj)]
  nlinarith

theorem nearest_width_sequence {s : Sequence} (hs : s.Base) :
    ∃ K : ℕ → ℕ, PureWidths s K ∧
      (∀ i, NearestWidth (s.params i) (K i) (s.params i).w) ∧
      Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).w) atTop (𝓝 1) := by
  have hr i : 0 < (s.params i).r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
  have ht i : (s.params i).t < (s.params i).n := by
    have hu := (hs.1 i).2.2.1
    have hv := (hs.1 i).1
    by_contra! h
    have hzero : (s.params i).d = 0 := by have := hv.2.2; omega
    simp [Parameters.u, hzero] at hu
    have := hv.2.1
    have := hv.2.2
    omega
  choose K hK using fun i => exists_nearest_width (s.params i) (hr i) (ht i) (s.params i).w
  refine ⟨K, ?_, hK, ?_⟩
  · refine Eventually.of_forall fun i => ⟨?_, (hK i).1⟩
    have hu := (hs.1 i).2.2.1
    have hrd : (s.params i).n ≤ (s.params i).r * (s.params i).d := by
      unfold Parameters.u at hu
      exact_mod_cast (sub_nonneg.mp hu)
    have hB : (s.params i).r * K i ≤ (s.params i).n := by
      have hm := (hK i).1
      unfold width at hm
      omega
    exact Nat.le_of_mul_le_mul_left (hB.trans hrd) (hr i)
  · have hθ := (theta_width_tendsto hs).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hW := Sequence.width_tendsto hs
    have he : Tendsto (fun i => ((s.params i).W)⁻¹) atTop (𝓝 0) := hW.inv_tendsto_atTop
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he' := Metric.tendsto_nhds.mp he ε hε
    filter_upwards [he', hθ, hW.eventually_gt_atTop 0] with i hi hsmall hWi
    let a := s.params i
    have hdist := nearest_width_error (hs.1 i).1 (hs.1 i).2.2.1 (hK i) hsmall.le
    have hr' : (0 : ℝ) < a.r := by exact_mod_cast hr i
    have hw : 0 < a.w := mul_pos hr' hWi
    change dist ((width a (K i) : ℝ) / a.w) 1 < ε
    rw [Real.dist_eq, div_sub_one hw.ne', abs_div, abs_of_pos hw]
    apply (div_le_div_of_nonneg_right hdist hw.le).trans_lt
    have hRatio : (a.r : ℝ) / a.w = a.W⁻¹ := by
      unfold Parameters.w
      field_simp
    rw [hRatio]
    simpa only [Real.dist_eq, sub_zero, abs_inv, abs_of_pos hWi] using hi


noncomputable def caseE_error (a : Parameters) (C : ℝ) : ℝ :=
  C * (Real.log a.W / a.lam) ^ (1 / 4 : ℝ) * (1 + a.Z)

theorem caseE_error_tendsto {s : Sequence} (hs : s.Base) (hE : CaseE s)
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun i => caseE_error (s.params i) C) atTop (𝓝 0) := by
  obtain ⟨M, hM, hLogW⟩ := caseE_log_width hs hE
  obtain ⟨D, hD, hZ⟩ := hE.2.1
  have hW := (Sequence.width_tendsto hs).eventually_gt_atTop 1
  have hL := hE.1.eventually_gt_atTop 1
  have hLogP := ((isLittleO_log_rpow_atTop (r := 1/4) (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num))
  have hLog := hE.1.eventually hLogP
  let B := C * M ^ (1 / 4 : ℝ) * (1 + Real.sqrt D)
  have hB := (tendsto_rpow_neg_atTop (y := 1/16) (by norm_num)).comp hE.1
  have hUpper : Tendsto (fun i => B * (s.params i).lam ^ (-(1 / 16) : ℝ)) atTop (𝓝 0) :=
    by simpa using hB.const_mul B
  refine tendsto_const_nhds.squeeze' hUpper ?_ ?_
  · filter_upwards [hW, hL] with i hWi hLi
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg
      (div_nonneg (Real.log_nonneg hWi.le) (zero_lt_one.trans hLi).le) _))
      (by unfold Parameters.Z; positivity)
  filter_upwards [hW, hL, hLog, hLogW, hZ] with i hWi hLi hlog hlogW hz
  let a := s.params i
  change ‖Real.log a.lam‖ ≤ 1 * ‖a.lam ^ (1 / 4 : ℝ)‖ at hlog
  have hl : 0 < a.lam := zero_lt_one.trans hLi
  have hlo : 0 ≤ Real.log a.lam := Real.log_nonneg hLi.le
  have hw : 0 ≤ Real.log a.W := Real.log_nonneg hWi.le
  simp only [Real.norm_eq_abs, abs_of_nonneg hlo,
    abs_of_nonneg (Real.rpow_nonneg hl.le _), one_mul] at hlog
  rw [abs_of_nonneg hw, abs_of_nonneg hlo] at hlogW
  rw [abs_of_nonneg (Sequence.Zsq_nonneg hs i), abs_of_nonneg hlo] at hz
  have hP : Real.log a.W / a.lam ≤ M * a.lam ^ (-(3 / 4) : ℝ) := by
    rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hl, Real.rpow_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hlogW.trans (mul_le_mul_of_nonneg_left hlog hM.le)) hl.le
  have hQ : a.Z ≤ Real.sqrt D * a.lam ^ (1 / 8 : ℝ) := by
    have hsq := hz.trans (mul_le_mul_of_nonneg_left hlog hD.le)
    calc
      _ ≤ Real.sqrt (D * a.lam ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = _ := by
        rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow (a.lam ^ (1 / 4 : ℝ)),
          ← Real.rpow_mul hl.le]
        norm_num
  have hQ' : 1 + a.Z ≤ (1 + Real.sqrt D) * a.lam ^ (1 / 8 : ℝ) := by
    have hOne := Real.one_le_rpow hLi.le (show 0 ≤ (1 / 8 : ℝ) by norm_num)
    linarith
  have hPow : (Real.log a.W / a.lam) ^ (1 / 4 : ℝ) ≤
      M ^ (1 / 4 : ℝ) * a.lam ^ (-(3 / 16) : ℝ) := by
    calc
      _ ≤ (M * a.lam ^ (-(3 / 4) : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg hw hl.le) hP (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le]
        norm_num
  unfold caseE_error
  calc
    _ ≤ (C * (M ^ (1 / 4 : ℝ) * a.lam ^ (-(3 / 16) : ℝ))) *
        ((1 + Real.sqrt D) * a.lam ^ (1 / 8 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPow hC.le) hQ'
        (by unfold Parameters.Z; positivity) (by positivity)
    _ = B * a.lam ^ (-(1 / 16) : ℝ) := by
      unfold B
      rw [show (-(1 / 16) : ℝ) = -(3 / 16) + 1 / 8 by norm_num, Real.rpow_add hl]
      ring

theorem caseE_closeness {s : Sequence} (hs : s.Base) (hE : CaseE s) (hG3 : Stmt_G3) :
    ∃ K : ℕ → ℕ, PureWidths s K ∧ RelClose s K ∧
      Tendsto (fun i => (width (s.params i) (K i) : ℝ) / (s.params i).w) atTop (𝓝 1) := by
  obtain ⟨K, hPure, hNear, hw⟩ := nearest_width_sequence hs
  obtain ⟨C, hC, hG3⟩ := hG3 s hs hE.1 hE.2.1 (caseE_log_width hs hE)
  have hClose := hG3 K (Eventually.of_forall hNear)
  refine ⟨K, hPure, ?_, hw⟩
  unfold RelClose LittleO
  intro ε hε
  have he := (caseE_error_tendsto hs hE hC).eventually (gt_mem_nhds hε)
  filter_upwards [hClose, he] with i hi hei
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact hi.trans (mul_le_mul_of_nonneg_right hei.le (Nat.cast_nonneg _))


theorem caseE_largeZ_block {s : Sequence} (hs : s.Base) (hm : s.Maximum)
    (hE : CaseE s) {c : ℝ} (hc : 0 < c) (hZ : ∀ᶠ i in atTop, c ≤ (s.params i).Z)
    (hG3 : Stmt_G3) (hRank : Stmt_21_1) {c₁ δ₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3) (hX1 : Stmt_X1 c₁ δ₀) : s.EventuallyBlock := by
  obtain ⟨K, hPure, hClose, hn⟩ := caseE_closeness hs hE hG3
  have hθ := hs.2.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hLamTheta : ∀ᶠ i in atTop, c^2 / 8 ≤ (s.params i).lam * (s.params i).θ := by
    filter_upwards [hθ, hZ] with i hθi hi
    have hz := pow_le_pow_left₀ hc.le hi 2
    rw [show (s.params i).Z ^ 2 = (s.params i).Zsq from
      Real.sq_sqrt (Sequence.Zsq_nonneg hs i)] at hz
    have hBound := (rough_zsq_bounds (hs.1 i).1 (hs.1 i).2.2.1 (by exact hθi.le)).2
    linarith
  have ⟨hAs, hαβ⟩ := near_width_A hs hPure hc₁' hn
  exact hX1 s K hs hm hPure hClose hAs
    (Or.inl (near_width_slope hs hPure hc₁ hc₁' hn hRank (by positivity) hLamTheta))
    (fun h => (h hαβ).elim)

end Window

module

public import Joined.Window.CaseE
public import Joined.Window.LocationMinimum

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem location_width_comparable {s : Sequence} (hs : s.Base) (hCase : LocationCase s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop, κ * (s.params i).w ≤ (s.params i).locationWidth ∧
      (s.params i).locationWidth ≤ (s.params i).w := by
  have hlog : (2/3 : ℝ) < Real.log 2 := by
    simpa only [mul_one, show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num] using Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
  let c := ((2/3 : ℝ) + Real.log 2) / 2
  have hc : (2/3 : ℝ) < c := by dsimp [c]; linarith
  have hclog : c < Real.log 2 := by dsimp [c]; linarith
  have hLam : ∀ᶠ i in atTop, c ≤ (s.params i).lam := by
    rcases hCase with ⟨L, hS, hL⟩ | hΔ
    · exact (hS.2.eventually (lt_mem_nhds (hclog.trans_le hL))).mono fun _ h => h.le
    · exact hΔ.1.eventually_ge_atTop c
  let κ := 1 - (2/3 : ℝ) / c
  have hcp : 0 < c := by linarith
  have hκ : 0 < κ := sub_pos.mpr ((div_lt_one hcp).mpr hc)
  have hκ₁ : κ ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hLam] with i hi
  let a := s.params i
  have hv := (hs.1 i).1
  have hu := (hs.1 i).2.2.1
  have hr : 0 < (a.r : ℝ) := by exact_mod_cast ((by decide : 0 < 3).trans_le hv.1)
  have hn : 0 < (a.n : ℝ) := by
    exact_mod_cast (show 0 < a.n from by
      have ht : 1 ≤ a.t := hv.2.1
      have hn : a.t + a.d ≤ a.n := hv.2.2
      omega)
  have hU : 0 ≤ a.U := div_nonneg (by exact_mod_cast hu) hr.le
  have hL : 0 < a.lam := hcp.trans_le hi
  have hD : 0 < 2 * a.lam + a.U := by linarith
  have hD' : 0 < 2 * a.lam + a.U - 1 := by linarith
  have hEq : a.w = a.lam / (2 * a.lam + a.U) * a.n := by
    rw [(width_parameters hv hu).2.2.2.2.1]
    unfold Parameters.lam Parameters.U
    field_simp
    ring
  have hLoc : a.locationWidth = (a.lam - 2/3) / (2 * a.lam + a.U - 1) * a.n := by
    unfold Parameters.locationWidth Parameters.locationX Parameters.locationA Parameters.locationB
    congr 2
    ring
  rw [hEq, hLoc, ← mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hn.le
    rw [← mul_div_assoc]
    have hK : κ * a.lam ≤ a.lam - 2/3 := by
      have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ (2/3 : ℝ) / c by positivity)
      have he : (2/3 : ℝ) / c * c = 2/3 := div_mul_cancel₀ _ hcp.ne'
      dsimp [κ]
      nlinarith only [h, he]
    exact (div_le_div_of_nonneg_right hK hD.le).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr (hc.le.trans hi)) hD' (by linarith))
  · apply mul_le_mul_of_nonneg_right _ hn.le
    apply (div_le_div_iff₀ hD' hD).mpr
    nlinarith only [hL, hU]

theorem exists_location_width {s : Sequence} (hs : s.Base) (hCase : LocationCase s) :
    ∃ K : ℕ → ℕ, LocationWidths s K ∧ Tendsto K atTop atTop := by
  obtain ⟨κ, hκ, hComp⟩ := location_width_comparable hs hCase
  let a := s.params
  let v i := (a i).locationWidth
  have hΘ := theta_width_tendsto hs
  have hW := Sequence.width_tendsto hs
  have hr i : 0 < ((a i).r : ℝ) := by
    exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hW_eq i : (a i).w = (a i).r * (a i).W := rfl
  have hvInf : Tendsto (fun i => v i / (a i).r) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hW.const_mul_atTop hκ)
    filter_upwards [hComp] with i hi
    apply (le_div_iff₀ (hr i)).mpr
    convert hi.1 using 1
    rw [hW_eq]
    ring
  let z i := (v i - (a i).t) / (a i).r
  have ht_le : ∀ᶠ i in atTop, (a i).t ≤ v i := by
    filter_upwards [hComp, hΘ.eventually (gt_mem_nhds hκ)] with i hi ht
    have hpos := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.1
    have hw : 0 < (a i).w := by
      have hL : 0 < (a i).lam := (by norm_num : (0 : ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)
      exact mul_pos (hr i) (div_pos hL hpos)
    have he : (a i).w * (a i).ϑ = (a i).t := by
      unfold Parameters.w Parameters.W Parameters.lam
      field_simp [hpos.ne', (hr i).ne']
      exact mul_div_cancel_right₀ _ hpos.ne'
    rw [← he]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ht.le hw.le).trans hi.1
  let K i := ⌊z i⌋₊
  have hZ : Tendsto z atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hvInf.const_mul_atTop (show 0 < (1/2 : ℝ) by norm_num))
    filter_upwards [hComp, hΘ.eventually (gt_mem_nhds (show 0 < κ/2 by positivity))] with i hi ht
    have hpos := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.1
    have hw : 0 < (a i).w := by
      have hL : 0 < (a i).lam := (by norm_num : (0 : ℝ) < 1/100).trans_le (Sequence.lambda_lower hs i)
      exact mul_pos (hr i) (div_pos hL hpos)
    have he : (a i).w * (a i).ϑ = (a i).t := by
      unfold Parameters.w Parameters.W Parameters.lam
      field_simp [hpos.ne', (hr i).ne']
      exact mul_div_cancel_right₀ _ hpos.ne'
    dsimp [z]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hr i).le
    have h := mul_le_mul_of_nonneg_right ht.le hw.le
    nlinarith only [h, he, hi.1]
  have hKI : Tendsto K atTop atTop := tendsto_nat_floor_atTop.comp hZ
  have hRound : ∀ᶠ i in atTop, (width (a i) (K i) : ℝ) ≤ v i ∧
      v i < (width (a i) (K i) : ℝ) + (a i).r := by
    filter_upwards [ht_le] with i hi
    have hz : 0 ≤ z i := div_nonneg (sub_nonneg.mpr hi) (hr i).le
    have hlow := (le_div_iff₀ (hr i)).mp (Nat.floor_le hz)
    have hhigh := (div_lt_iff₀ (hr i)).mp (Nat.lt_floor_add_one (z i))
    have hm : (width (a i) (K i) : ℝ) = (a i).t + ((a i).r : ℝ) * (K i) :=
      by simp [width]
    change (K i : ℝ) * (a i).r ≤ v i - (a i).t at hlow
    change v i - (a i).t < ((K i : ℝ) + 1) * (a i).r at hhigh
    rw [hm]
    constructor <;> nlinarith only [hlow, hhigh]
  refine ⟨K, ⟨?_, ?_⟩, hKI⟩
  · filter_upwards [hRound, hComp] with i hR hC
    have hn : 0 < ((a i).n : ℝ) := by
      have hv := (hs.1 i).1
      exact_mod_cast (show 0 < (a i).n from by
        have ht : 1 ≤ (a i).t := hv.2.1
        have hn : (a i).t + (a i).d ≤ (a i).n := hv.2.2
        omega)
    have hw := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.2.2.2.2.1
    have hm' : width (a i) (K i) < (a i).n := by
      exact_mod_cast (show (width (a i) (K i) : ℝ) < (a i).n by linarith [hR.1, hC.2])
    have hrd : (a i).n ≤ (a i).r * (a i).d := by
      have hu := (hs.1 i).2.2.1
      unfold Parameters.u at hu
      exact_mod_cast (sub_nonneg.mp hu)
    have hKbound : (a i).r * K i ≤ (a i).n := by unfold width at hm'; omega
    exact ⟨Nat.le_of_mul_le_mul_left (hKbound.trans hrd) (by exact_mod_cast hr i), hm'⟩
  · have hi : Tendsto (fun i => (v i / (a i).r)⁻¹) atTop (𝓝 0) := hvInf.inv_tendsto_atTop
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hRound, hvInf.eventually_gt_atTop 0, Metric.tendsto_nhds.mp hi ε hε] with i hR hVi hεi
    have hv : 0 < v i := (div_pos_iff.mp hVi).resolve_right (fun h => (not_lt_of_ge (hr i).le) h.2) |>.1
    change dist ((width (a i) (K i) : ℝ) / v i) 1 < ε
    rw [Real.dist_eq, div_sub_one hv.ne', abs_div, abs_of_nonpos (sub_nonpos.mpr hR.1), abs_of_pos hv]
    have hε' : (a i).r / v i < ε := by
      simpa [inv_div, Real.dist_eq, abs_of_nonneg (hr i).le, abs_of_pos hv, abs_of_nonneg (div_nonneg (hr i).le hv.le)] using hεi
    exact ((div_lt_div_iff_of_pos_right hv).mpr (by linarith only [hR.2])).trans hε'

end Window

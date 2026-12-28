module

public import Joined.Recover.LogWidthProjectionBudget
public import Joined.Recover.LogWidthWindowRates

@[expose] public section

open Diffuse

namespace Window.Recover

theorem nearest_center_error_budget (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (hd : 0 < a.d) {K : ℕ} (hm : 0 < width a K) (hmn : width a K < a.n)
    (hW : 16 ≤ a.W) (hmw : |(width a K : ℝ)-a.w| ≤ a.r)
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hEdge : (Real.sqrt a.W)⁻¹ ≤ β) (hZ : 0 < a.Z)
    (hσ : 0 < Real.sqrt (a.p*(1-a.p))) (error : ℕ → ℝ)
    (hErr : (a.r : ℝ)*error (width a K) ≤
      C*β*((a.t : ℝ)+(a.u : ℝ)*width a K/a.n)) :
    let m := width a K
    let σ := Real.sqrt (a.p*(1-a.p))
    let den := σ*‖prefixVec a.n m‖
    |((K : ℝ)-a.p*m)/den+a.Z| + error m/den ≤ (9+2*C)*β*a.Z := by
  dsimp only
  let m := width a K
  let σ := Real.sqrt (a.p*(1-a.p))
  let den := σ*‖prefixVec a.n m‖
  let S := ((a.t : ℝ)+(a.u : ℝ)*m/a.n)
  let ell := S/((a.r : ℝ)*den*a.Z)
  let W := a.W
  have hW' : 0 < W := by change 16 ≤ W at hW; linarith only [hW]
  have hD : 0 < den := mul_pos hσ (prefixVec_norm_pos hm hmn)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  obtain ⟨hn,_,_,_,_,_,hwn⟩ := width_center_identities a ha hu hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < a.n := by exact_mod_cast hmn
  have hNearest := nearest_width_odds_error hn hm' hmn' hr hW hwn hmw
  have hScore : 1 ≤ ell ∧ ell-1 ≤ 9/W^2 := by
    have h := bridge_parameters_ratio a ha hu hd hm hmn
    have he : (a.r : ℝ)*σ*‖prefixVec a.n m‖*a.Z=(a.r : ℝ)*den*a.Z := by dsimp [den]; ring
    change S/((a.r : ℝ)*σ*‖prefixVec a.n m‖*a.Z) = _ ∧ _ at h
    rw [he] at h
    exact ⟨h.2,by change S/((a.r : ℝ)*den*a.Z)-1 ≤ _; rw [h.1]; exact hNearest.2.2.1⟩
  have hW₂ : 9/W^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hW')).mpr
    change 16 ≤ W at hW
    nlinarith only [mul_le_mul (show (16 : ℝ) ≤ W by exact hW) hW (by norm_num) hW'.le]
  have hell : ell ≤ 2 := by linarith only [hScore.2,hW₂]
  have hWβ : 1/W^2 ≤ β := by
    have hSq : Real.sqrt W ≤ W^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt hW'.le]
      have h₁ : 1 ≤ W := by change 16 ≤ W at hW; linarith only [hW]
      have h₂ := pow_le_pow_right₀ h₁ (show 1 ≤ 4 by norm_num)
      simpa only [pow_one,← pow_mul,show (2 : ℕ)*2=4 by norm_num] using h₂
    have h := inv_anti₀ (Real.sqrt_pos.mpr hW') hSq
    rw [← one_div] at h
    exact h.trans hEdge
  have hS : ell*((a.r : ℝ)*den*a.Z)=S :=
    div_mul_cancel₀ _ (mul_pos (mul_pos hr hD) hZ).ne'
  have hMean := pure_width_gaussian_mean a ha K
  change a.p*m-K=S/(a.r : ℝ) at hMean
  have hCent : ((K : ℝ)-a.p*m)/den+a.Z = -(ell-1)*a.Z := by
    have he : (K : ℝ)-a.p*m=-(S/(a.r : ℝ)) := by linarith only [hMean]
    rw [he,← hS]
    field_simp [hr.ne',hD.ne'] <;> ring
  have h₁ : |((K : ℝ)-a.p*m)/den+a.Z| ≤ 9*β*a.Z := by
    rw [hCent,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hScore.1) hZ.le)]
    have h := mul_le_mul_of_nonneg_left hWβ (by norm_num : (0 : ℝ) ≤ 9)
    rw [mul_one_div] at h
    exact mul_le_mul_of_nonneg_right (hScore.2.trans h) hZ.le
  have h₂ : error m/den ≤ 2*C*β*a.Z := by
    have hev := hErr
    change (a.r : ℝ)*error m ≤ C*β*S at hev
    rw [← hS] at hev
    apply (div_le_iff₀ hD).mpr
    apply le_of_mul_le_mul_left _ hr
    have h := mul_le_mul_of_nonneg_left hell (show 0 ≤ C*β*(a.r : ℝ)*den*a.Z by positivity)
    nlinarith only [h,hev]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Window.Recover

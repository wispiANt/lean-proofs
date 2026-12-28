module

public import Joined.Recover.LogWidthBarrier
public import Joined.Recover.WidthGeometry

@[expose] public section

open Diffuse

namespace Window.Recover

theorem nearest_width_rounding (a : Parameters) (ha : a.Valid) {w : ℝ}
    (ht : (a.t : ℝ) ≤ w) (hwn : w < a.n) {K : ℕ} (hK : NearestWidth a K w) :
    |(width a K : ℝ)-w| ≤ a.r := by
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  let q := (w-a.t)/(a.r : ℝ)
  let J := ⌊q⌋₊
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht) hr.le
  have hJ₁ := Nat.floor_le hq
  have hJ₂ := Nat.lt_floor_add_one q
  have hUpper : (width a J : ℝ) ≤ w := by
    have h := mul_le_mul_of_nonneg_right hJ₁ hr.le
    unfold q at h
    rw [div_mul_cancel₀ _ hr.ne'] at h
    simp only [width,Nat.cast_add,Nat.cast_mul]
    linarith only [h]
  have hLower : w-(a.r : ℝ) ≤ (width a J : ℝ) := by
    have h := mul_lt_mul_of_pos_right hJ₂ hr
    unfold q at h
    rw [div_mul_cancel₀ _ hr.ne'] at h
    simp only [width,Nat.cast_add,Nat.cast_mul]
    nlinarith only [h]
  have hJ : width a J < a.n := by exact_mod_cast hUpper.trans_lt hwn
  refine (hK.2 J hJ).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hUpper)]
  linarith only [hLower]

theorem pure_width_gaussian_mean (a : Parameters) (ha : a.Valid) (K : ℕ) :
    a.p*(width a K : ℝ)-K = ((a.t : ℝ)+(a.u : ℝ)*width a K/a.n)/(a.r : ℝ) := by
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  have hn : (0 : ℝ) < a.n := by exact_mod_cast (ha.2.1.trans (Nat.le_add_right _ _)
    |>.trans ha.2.2 |>.trans_lt' (by decide : 0 < 1))
  rw [Parameters.p,Parameters.u,width]
  push_cast
  field_simp [hr.ne',hn.ne'] <;> ring

/-- Formula (9.1) for the parameters of the uniform slice. -/
theorem bridge_parameters_ratio (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (hd : 0 < a.d) {j : ℕ} (hj : 0 < j) (hjn : j < a.n) :
    let σ := Real.sqrt (a.p*(1-a.p))
    let y := (j : ℝ)*(a.n-a.w)/(a.w*(a.n-j))
    ((a.t : ℝ)+(a.u : ℝ)*j/a.n)/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z) =
      (Real.sqrt y+(Real.sqrt y)⁻¹)/2 ∧
    1 ≤ ((a.t : ℝ)+(a.u : ℝ)*j/a.n)/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z) := by
  dsimp only
  obtain ⟨hn,ht,hu',hv,hw,_,_⟩ := width_center_identities a ha hu hd
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  have hp : 0 < a.p := div_pos (by exact_mod_cast hd) hn
  have hp₁ : a.p < 1 := (div_lt_one hn).mpr (by
    exact_mod_cast (show a.d < a.n by have := ha.2.1; have := ha.2.2; omega))
  let σ := Real.sqrt (a.p*(1-a.p))
  have hVar := mul_pos hp (sub_pos.mpr hp₁)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hVar
  have hσ₂ : σ^2 = a.p*(1-a.p) := Real.sq_sqrt hVar.le
  have hZsq : a.Zsq = 4*(a.t : ℝ)*(a.t+a.u)/((a.n : ℝ)*(a.r : ℝ)^2*σ^2) := by
    rw [hσ₂]
    unfold Parameters.Zsq
    ring
  have hZsq₀ : 0 < a.Zsq := by rw [hZsq]; positivity
  have hZ : 0 < a.Z := Real.sqrt_pos.mpr hZsq₀
  have hZ₂ : a.Z^2 = _ := (Real.sq_sqrt hZsq₀.le).trans hZsq
  have hw' : a.w=(a.n : ℝ)*a.t/(2*a.t+(a.u : ℝ)) := by
    rw [hw,Parameters.ϑ]
    have h := show (0 : ℝ) < 2*a.t+(a.u : ℝ) by positivity
    field_simp [hn.ne',h.ne'] <;> ring
  rw [hw']
  exact normalized_cut_geometry hn (by exact_mod_cast hj) (by exact_mod_cast hjn) ht hu'
    hr hσ (prefixVec_norm_pos hj hjn) hZ (prefixVec_sq_norm (hj.trans hjn) hjn.le) hZ₂

end Window.Recover

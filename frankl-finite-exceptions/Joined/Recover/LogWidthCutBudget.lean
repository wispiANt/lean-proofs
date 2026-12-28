module

public import Joined.Recover.LogWidthProjectionBudget

@[expose] public section

open Diffuse

namespace Window.Recover

/-- Insert the local odds and projection estimates into the all-cut
separation bound that is used before applying C50 Theorem 4. -/
theorem log_width_cut_budget (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (hd : 0 < a.d) {m : ℕ} (hm : 0 < m) (hmn : m < a.n)
    (hW : 16 ≤ a.W) (hmw : |(m : ℝ)-a.w| ≤ a.r)
    {β C : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hC : 0 ≤ C) (hCB : C*β ≤ 1/2) (hEdge : (Real.sqrt a.W)⁻¹ ≤ β)
    (hZ : 0 < a.Z) (hσ : 0 < Real.sqrt (a.p*(1-a.p)))
    (error : ℕ → ℝ) (hError : ∀ j, 0 < j → j < a.n →
      (a.r : ℝ)*error j ≤ C*β*((a.t : ℝ)+(a.u : ℝ)*j/a.n)) :
    let σ := Real.sqrt (a.p*(1-a.p))
    let δ := β^(3/4 : ℝ)
    let R := a.Z*(1-(C+3+(3/4 : ℝ)*3^(4/3 : ℝ))*β)
    ∀ j, 0 < j → j < a.n →
      (a.r : ℝ)*R+(a.r : ℝ)*(δ*a.Z)*‖unitPrefix a.n j -
        inner ℝ (unitPrefix a.n m) (unitPrefix a.n j) • unitPrefix a.n m‖ ≤
      ((a.t : ℝ)+(a.u : ℝ)*j/a.n-(a.r : ℝ)*error j)/(σ*‖prefixVec a.n j‖) := by
  dsimp only
  intro j hj hjn
  let σ := Real.sqrt (a.p*(1-a.p))
  let δ := β^(3/4 : ℝ)
  let Q := (Real.sqrt a.W)⁻¹
  let u := unitPrefix a.n j
  let v := unitPrefix a.n m
  let P := ‖u-inner ℝ v u • v‖
  let H := (a.t : ℝ)+(a.u : ℝ)*j/a.n
  let D := σ*‖prefixVec a.n j‖
  let s := H/((a.r : ℝ)*D*a.Z)-1
  let R := a.Z*(1-(C+3+(3/4 : ℝ)*3^(4/3 : ℝ))*β)
  have hDen : 0 < D := mul_pos hσ (prefixVec_norm_pos hj hjn)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1)
  have hsEq : H/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z)=1+s := by
    have he : (a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z=(a.r : ℝ)*D*a.Z := by dsimp [D]; ring
    rw [he]
    dsimp [s]
    ring
  have hBar := (bridge_parameters_ratio a ha hu hd hj hjn).2
  change 1 ≤ H/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z) at hBar
  rw [hsEq] at hBar
  have hs : 0 ≤ s := by linarith only [hBar]
  have hProj := log_width_projection_budget a ha hu hd hm hmn hj hjn hW hmw
  change P ≤ 3*((H/((a.r : ℝ)*σ*‖prefixVec a.n j‖*a.Z)-1)^(1/4 : ℝ)+Q) at hProj
  rw [hsEq,add_sub_cancel_left] at hProj
  have hδ₀ : 0 ≤ δ := Real.rpow_nonneg hβ.le _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one hβ.le hβ₁ (by norm_num)
  have hQ : δ*Q ≤ β :=
    (mul_le_of_le_one_left (by positivity : 0 ≤ Q) hδ₁).trans hEdge
  have hAbs := log_width_enlargement_radius hβ.le (by norm_num : (0 : ℝ) ≤ 3) hs hCB hQ
  have hLoss := mul_le_mul_of_nonneg_left hProj hδ₀
  have h₁ : R+a.Z*δ*P ≤ a.Z*((1-C*β)*(1+s)) := by
    have h := mul_le_mul_of_nonneg_left hAbs hZ.le
    have h' := mul_le_mul_of_nonneg_left hLoss hZ.le
    dsimp only [R] at *
    nlinarith only [h,h']
  have h₂ : (a.r : ℝ)*a.Z*((1-C*β)*(1+s)) ≤ (H-(a.r : ℝ)*error j)/D := by
    have hb := hError j hj hjn
    change (a.r : ℝ)*error j ≤ C*β*H at hb
    have hDenEq : (1+s)*((a.r : ℝ)*D*a.Z)=H := by
      dsimp only [s]
      rw [show 1+(H/((a.r : ℝ)*D*a.Z)-1)=H/((a.r : ℝ)*D*a.Z) by ring,
        div_mul_cancel₀ _ (mul_pos (mul_pos hr hDen) hZ).ne']
    apply (le_div_iff₀ hDen).mpr
    have h := congrArg (fun x => (1-C*β)*x) hDenEq
    nlinarith only [h,hb]
  change (a.r : ℝ)*R+(a.r : ℝ)*(δ*a.Z)*P ≤ (H-(a.r : ℝ)*error j)/D
  calc
    _ = (a.r : ℝ)*(R+a.Z*δ*P) := by ring
    _ ≤ (a.r : ℝ)*(a.Z*((1-C*β)*(1+s))) := mul_le_mul_of_nonneg_left h₁ hr.le
    _ = (a.r : ℝ)*a.Z*((1-C*β)*(1+s)) := by ring
    _ ≤ _ := h₂

end Window.Recover

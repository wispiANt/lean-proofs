module

public import FixedProof.GaussianReadout

@[expose] public section

open Finset

namespace Nonlinear
noncomputable section

variable {r : ℕ}

def penaltyArgument (i j : Fin r) (z : ℝ) (x : Fin r → ℝ) : ℝ :=
  if j = i then z - x j else -((r : ℝ) - 1) * (z - x j)

theorem system_cutoff_derivative (hr : 2 ≤ r) (C₀ δ α' α : ℝ)
    (W : (Fin r → ℝ) → ℝ) (i j : Fin r) (x : Fin r → ℝ) (z : ℝ) :
    HasDerivAt (fun u => nonlinearSystem C₀ δ α' α W i j u x)
      (rowWeight δ α' α W i x * Real.exp (slope C₀ (x i) * saturation (penaltyArgument i j z x))) z := by
  let b := (r : ℝ) - 1
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have b0 : b ≠ 0 := by dsimp [b]; linarith
  have hd : HasDerivAt (fun u : ℝ => u - x j) 1 z := (hasDerivAt_id z).sub_const _
  by_cases h : j = i
  · have hχ := (penalty_derivative C₀ (x i) (z - x j)).comp z hd
    have H := ((hasDerivAt_id z).fun_add hχ).const_mul (rowWeight δ α' α W i x)
    simp only [h, ite_true, id, Function.comp_apply, mul_one, add_sub_cancel] at H
    simp only [nonlinearSystem, penaltyArgument, h, ite_true]
    convert H using 1
  · have harg : HasDerivAt (fun u : ℝ => -b * (u - x j)) (-b) z := by
      simpa only [mul_one] using hd.const_mul (-b)
    have hχ := (penalty_derivative C₀ (x i) (-b * (z - x j))).comp z harg
    have H := ((hasDerivAt_id z).fun_sub (hχ.div_const b)).const_mul
      (rowWeight δ α' α W i x)
    have scalar (E : ℝ) : 1 - (E - 1) * -b / b = E := by field_simp; ring
    simp only [id, Function.comp_apply, scalar] at H
    simp only [nonlinearSystem, penaltyArgument, if_neg h]
    convert H using 1

theorem normalizedWeight_cap (hr : 2 ≤ r) (j : Fin r) {a Q : ℝ}
    (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hq : a * Q ≤ 1 / 2) (x : Fin r → ℝ) :
    normalizedWeight j a Q x ≤ 2 * gw a x := by
  have hk := kap_half hr j ha hQ hq
  have hkp : 0 < kap j a Q := by linarith
  unfold normalizedWeight
  rw [div_le_iff₀ hkp]
  have hk' : 1 ≤ 2 * kap j a Q := by linarith
  calc
    gw a x ≤ gw a x * (2 * kap j a Q) :=
      le_mul_of_one_le_right (Real.exp_pos _).le hk'
    _ = _ := by ring

/-- Zeroth spatial order of the weighted cutoff-derivative estimate.
The bound is uniform in z and improves to Gaussian decay. -/
theorem cutoff_derivative_bound (hr : 2 ≤ r) {C₀ δ α' α a aMin κ Q : ℝ}
    (hC₀ : 0 ≤ C₀) (hMin : 0 < aMin) (ha : aMin ≤ a)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4) (hQ : 0 ≤ Q) (hq : 4 * a * Q ≤ 1 / 2)
    (i j k : Fin r) (x : Fin r → ℝ) (z : ℝ) :
    |deriv (fun u => nonlinearSystem C₀ δ α' α (matchedWeight k a κ Q) i j u x) z| ≤
      (2 * Real.exp (2 * C₀ + 2 * C₀ ^ 2 / aMin)) *
        Real.exp (-(aMin / 2) * ∑ l, x l ^ 2) := by
  have a0 : 0 ≤ a := hMin.le.trans ha
  have hq' : a * Q ≤ 1 / 2 := by nlinarith [mul_nonneg a0 hQ]
  have hkap := kap_half hr k (by positivity : 0 ≤ 4 * a) hQ hq
  have hkap' : 0 < kap k (4 * a) Q := by linarith
  have W0 := matchedWeight_nonneg hr k a0 hκ' hQ hq x
  have hW : matchedWeight k a κ Q x ≤ 2 * gw a x := by
    refine (sub_le_self _ (mul_nonneg hκ ?_)).trans (normalizedWeight_cap hr k a0 hQ hq' x)
    unfold normalizedWeight gw
    positivity
  have U0 : 0 ≤ rowWeight δ α' α (matchedWeight k a κ Q) i x :=
    mul_nonneg W0 (mask_nonneg δ α' α i x)
  have hU : rowWeight δ α' α (matchedWeight k a κ Q) i x ≤ 2 * gw a x :=
    (mul_le_of_le_one_right W0 (mask_le_one δ α' α i x)).trans hW
  rw [(system_cutoff_derivative hr C₀ δ α' α _ i j x z).deriv,
    abs_of_nonneg (mul_nonneg U0 (Real.exp_pos _).le)]
  let E := ∑ l, x l ^ 2
  have E0 : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have sqi : x i ^ 2 ≤ E := single_le_sum (f := fun l => x l ^ 2)
    (fun l _ => sq_nonneg _) (mem_univ i)
  have hroot : Real.sqrt (1 + x i ^ 2) ≤ 1 + |x i| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs (x i), abs_nonneg (x i)]⟩
  have sl := mul_le_mul_of_nonneg_left hroot hC₀
  have arg : saturation (penaltyArgument i j z x) ≤ 2 :=
    (abs_le.mp (saturation_bound _)).2
  have absq : 2 * C₀ * |x i| ≤ aMin / 2 * x i ^ 2 + 2 * C₀ ^ 2 / aMin := by
    have h := sq_nonneg (aMin * |x i| - 2 * C₀)
    apply le_of_mul_le_mul_right _ hMin
    rw [add_mul, div_mul_cancel₀ _ hMin.ne']
    nlinarith only [h, sq_abs (x i),
      congrArg (fun u : ℝ => aMin ^ 2 * u) (sq_abs (x i))]
  have exponent : -a * E + slope C₀ (x i) * saturation (penaltyArgument i j z x) ≤
      2 * C₀ + 2 * C₀ ^ 2 / aMin + -(aMin / 2) * E := by
    have h1 := mul_le_mul_of_nonneg_left arg (slope_nonneg hC₀ (x i))
    have h2 := mul_le_mul_of_nonneg_left sqi (show 0 ≤ aMin / 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right ha E0
    unfold slope at h1 ⊢
    nlinarith only [h1, h2, h3, mul_le_mul_of_nonneg_right sl (show (0 : ℝ) ≤ 2 by norm_num), absq]
  calc
    _ ≤ (2 * gw a x) * Real.exp (slope C₀ (x i) * saturation (penaltyArgument i j z x)) :=
      mul_le_mul_of_nonneg_right hU (Real.exp_pos _).le
    _ ≤ _ := by
      unfold gw
      change (2 * Real.exp (-a * E)) * _ ≤ _
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by norm_num)

end
end Nonlinear

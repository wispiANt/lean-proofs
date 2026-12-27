module

public import Single

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace TwoColours
variable {r : ℕ} {C : Clock r} {dh dy m : ℝ → ℝ}

def transferFactor (r j : ℕ) :=
  (4:ℝ)^r * ((r-1-1).choose j:ℝ) / (↑(r-1:ℕ):ℝ)^j

def transferPrimitive (r j : ℕ) (x : ℝ) :=
  transferFactor r j * primitive ((r-1-1)+(r-1-j)) (r-1-1) x

lemma SmoothClock.transfer_eq (s : SmoothClock C dh dy m)
    {j : ℕ} (hj : j < r-1) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    singleT C dh m j v * mu C m v =
      transferFactor r j * (C.h v^(r-1-1)*(1-C.h v)^(r-1-j-1)*dh v) := by
  have hq := sub_pos.mpr hv.2
  have he : 1-C.h v = (1-v)*(1-eta C v) := by unfold eta; field_simp; ring
  have hk : (1-v)^(r-1) = (1-v)^(j+1)*(1-v)^(r-1-j-1) := by
    rw [← pow_add,show j+1+(r-1-j-1) = r-1 by omega]
  have hb := scale_eq C hv (s.pos _ hv) 1 (by omega) (by omega)
  unfold singleT transferFactor
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,he,mul_pow]
  rw [hk] at hb
  have h1 : (0:ℝ) < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  field_simp
  linear_combination dh v * ((r-1-1).choose j:ℝ) * (1-eta C v)^(r-1-j-1) * hb

lemma SmoothClock.transfer_deriv (s : SmoothClock C dh dy m)
    {j : ℕ} (hj : j < r-1) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (fun t => transferPrimitive r j (C.h t))
      (singleT C dh m j v * mu C m v) (Ioi v) v := by
  rw [s.transfer_eq hj hv]
  have h := (primitive_deriv ((r-1-1)+(r-1-j)) (r-1-1) (C.h v)).comp_hasDerivWithinAt v
    (s.h v hv)
  rw [Nat.add_sub_cancel_left] at h
  exact h.const_mul _

theorem SmoothClock.transfer_integral (s : SmoothClock C dh dy m)
    {j : ℕ} (hj : j < r-1) {l p : ℝ} (hl : 0 < l) (hle : l ≤ p) (hp : p < 1) :
    IntegrableOn (fun v => singleT C dh m j v * mu C m v) (Icc l p) ∧
    (∫ v in Icc l p, singleT C dh m j v * mu C m v) =
      transferPrimitive r j (C.h p) - transferPrimitive r j (C.h l) := by
  have hs : Icc l p ⊆ Ioo (0:ℝ) 1 := fun _ hv => ⟨hl.trans_le hv.1,hv.2.trans_lt hp⟩
  have hc : ContinuousOn (fun t => transferPrimitive r j (C.h t)) (Icc l p) :=
    (show Continuous (transferPrimitive r j) from continuous_const.mul
      (intervalIntegral.continuous_primitive (f := fun x : ℝ =>
        x^(r-1-1)*(1-x)^((r-1-1)+(r-1-j)-(r-1-1)-1))
        (by intro a b; apply Continuous.intervalIntegrable; fun_prop) 0)).comp_continuousOn
          (C.hc.mono (hs.trans Ioo_subset_Icc_self))
  have hd (v) (hv : v ∈ Ioo l p) := s.transfer_deriv hj (hs (Ioo_subset_Icc_self hv))
  have hi : IntegrableOn (fun v => singleT C dh m j v * mu C m v) (Icc l p) := by
    rw [IntegrableOn,← restrict_Ioc_eq_restrict_Icc]
    apply intervalIntegral.integrableOn_deriv_right_of_nonneg hc hd
    intro v hv
    have hv' := hs (Ioo_subset_Icc_self hv)
    rw [s.transfer_eq hj hv']
    have := C.hpos (Ioo_subset_Icc_self hv')
    have := survival_nn C (Ioo_subset_Icc_self hv')
    have := s.dh_nn hv'
    unfold transferFactor
    positivity
  refine ⟨hi,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle hc hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hi)

end TwoColours

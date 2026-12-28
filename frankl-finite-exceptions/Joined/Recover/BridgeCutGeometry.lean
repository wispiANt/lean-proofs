module

public import Joined.Recover.BridgeInputs
public import Joined.Recover.LogWidthGeometry

@[expose] public section

open Diffuse

namespace Window.Recover

noncomputable def unitPrefix (n j : ℕ) : Vec n :=
  ‖prefixVec n j‖⁻¹ • prefixVec n j

theorem prefixVec_sq_norm {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ‖prefixVec n j‖^2 = (j : ℝ)*(1-(j : ℝ)/n) := by
  rw [← real_inner_self_eq_norm_sq, prefixVec_covariance hn le_rfl hj]

theorem prefixVec_norm_pos {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    0 < ‖prefixVec n j‖ := by
  have hn := hj.trans hjn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjn' : (j : ℝ) < n := by exact_mod_cast hjn
  have he : 0 < (j : ℝ)*(1-(j : ℝ)/n) :=
    mul_pos hj' (sub_pos.mpr ((div_lt_one hn').mpr hjn'))
  rw [← prefixVec_sq_norm hn hjn.le] at he
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at he; norm_num at he)

theorem unitPrefix_norm {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    ‖unitPrefix n j‖ = 1 := by
  have h := prefixVec_norm_pos hj hjn
  rw [unitPrefix,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

/-- Squared correlation of two ordered cuts in bridge coordinates. -/
theorem unitPrefix_inner_sq {n j m : ℕ} (hj : 0 < j) (hjm : j ≤ m) (hm : m < n) :
    (inner ℝ (unitPrefix n j) (unitPrefix n m))^2 =
      (j : ℝ)*(n-m)/((m : ℝ)*(n-j)) := by
  have hjn := hjm.trans_lt hm
  have hjp := prefixVec_norm_pos hj hjn
  have hmp := prefixVec_norm_pos (hj.trans_le hjm) hm
  have hn := hj.trans hjn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hm' : (0 : ℝ) < m := by exact_mod_cast hj.trans_le hjm
  have hjn' : (j : ℝ) < n := by exact_mod_cast hjn
  have hmn' : (m : ℝ) < n := by exact_mod_cast hm
  have hjn'' := sub_pos.mpr hjn'
  have hmn'' := sub_pos.mpr hmn'
  simp only [unitPrefix,real_inner_smul_left,real_inner_smul_right,mul_pow,inv_pow]
  rw [prefixVec_covariance hn hjm hm.le, prefixVec_sq_norm hn hjn.le, prefixVec_sq_norm hn hm.le]
  have he (k : ℝ) : 1-k/n=(n-k)/n := by field_simp [hn'.ne']
  rw [he (j : ℝ),he (m : ℝ)]
  field_simp [hn'.ne',hj'.ne',hm'.ne',hjn''.ne',hmn''.ne'] <;> ring

/-- Correlation formula in the opposite ordering, and the odds bound
used for projecting off the central cut. -/
theorem unitPrefix_inner_log_lower {n j m : ℕ} (hj : 0 < j) (hjn : j < n)
    (hm : 0 < m) (hmn : m < n) :
    1-|Real.log ((j : ℝ)*(n-m)/((m : ℝ)*(n-j)))| ≤
      (inner ℝ (unitPrefix n j) (unitPrefix n m))^2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hjn' : (j : ℝ) < n := by exact_mod_cast hjn
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hy : 0 < (j : ℝ)*(n-m)/((m : ℝ)*(n-j)) :=
    div_pos (mul_pos hj' (sub_pos.mpr hmn')) (mul_pos hm' (sub_pos.mpr hjn'))
  have h := cut_correlation_lower hy
  obtain hjm | hmj := le_total j m
  · exact (h.trans (min_le_left _ _)).trans_eq (unitPrefix_inner_sq hj hjm hmn).symm
  · rw [real_inner_comm,unitPrefix_inner_sq hm hmj hjn]
    exact (h.trans (min_le_right _ _)).trans_eq (by rw [inv_div])

end Window.Recover

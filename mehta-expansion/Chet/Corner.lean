module

public import Chet.Signs

@[expose] public section

namespace Chet
noncomputable section
open PowerSeries Finset

variable {G H : Series} {m : ℕ} {r : ℝ}

theorem weight_diff (F : Series) (k : ℕ) :
    coeff (k+1) (F*weight) = coeff k (F*weight) + ∑ j ∈ range (k+1+1), coeff j F := by
  have h := geom_coeff F (k+1)
  rw [← weight_geom,← mul_assoc,mul_sub,mul_one,map_sub,shift] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem border_sum (F : Series) (m : ℕ) :
    (∑ i ∈ range m, (1 - ∑ j ∈ range (i+1), coeff j F)) + coeff m (F*weight) =
      (m:ℝ) + ∑ j ∈ range (m+1), coeff j F := by
  induction m with
  | zero =>
    rw [coeff0_mul,weight,coeff_mk]
    simp
  | succ n ih =>
    rw [sum_range_succ,weight_diff,Nat.cast_add_one]
    linarith

theorem corner_diff (hm : 0 < m) (hm0 : coeff m H = 0) :
    1 - (∑ i ∈ range m, (1 - ∑ j ∈ range (i+1), coeff j H)) =
      (1 - ∑ j ∈ range (m-1+1), coeff j H) + coeff m ((H-X)*weight) := by
  have e := border_sum H m
  rw [sum_range_succ,hm0] at e
  rw [Nat.sub_add_cancel hm,sub_mul,map_sub,mul_comm X]
  obtain _|n := m
  · omega
  rw [shift,weight,coeff_mk]
  unfold weight at e
  push_cast at e
  linarith

theorem corner_coeff (hm : 0 < m) (hr : coeff 0 H ≠ 0)
    (h : Normal m m r H) :
    ((m:ℝ)+1)*r^m*coeff m ((H-X)*weight) = coeff m (H^(m+1)) := by
  unfold Normal at h
  have e := h.mul H m le_rfl
  have f : (1-X*H⁻¹)*H = H-X := by
    rw [sub_mul,one_mul,mul_assoc,mul_comm H⁻¹,inv_eq H hr,mul_one]
  rw [mul_assoc _ (1-X*H⁻¹),f,mul_assoc (C _) _ (H-X),mul_assoc (C _) weight,
    mul_comm weight,sub_mul,mul_assoc (C _),← pow_succ,map_sub,
    coeff_C_mul,coeff_C_mul,coeff_C_mul] at e
  have v := coeff_D (H^(m+1)) m
  rw [D_pow,coeff_C_mul] at v
  have w : D (H^m)*H = C (m:ℝ)*(H^m*D H) := by
    obtain _|n := m
    · omega
    rw [D_pow,pow_succ,Nat.cast_add_one]
    ring
  rw [w,coeff_C_mul] at e
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by positivity)
  linarith only [congrArg (fun x : ℝ => ((m:ℝ)+1)*x) e,
      congrArg (fun x : ℝ => (m:ℝ)*x) v]

end
end Chet

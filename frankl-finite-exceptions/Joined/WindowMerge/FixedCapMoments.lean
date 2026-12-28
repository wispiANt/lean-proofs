module

public import Joined.WindowMerge.FixedScoreFourth
public import Joined.WindowMerge.MeasuredSplitRecenter

@[expose] public section

open MeasureTheory
namespace WindowMerge
private theorem power_absorption (x p q : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hq : p ≤ q) :
    x^p ≤ 1+x^q := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h hp).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  exact (Real.rpow_le_rpow_of_exponent_le h hq).trans (le_add_of_nonneg_left zero_le_one)

private theorem cap_point_bound (x y a p q : ℝ) (ha : 1 ≤ a)
    (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≤ 4) :
    |x|^q ≤ a^q*(16*(2+|x-y|^p+y^4/a^4)) := by
  have ha' : 0 < a := by linarith
  have hq' : 0 ≤ q := by linarith
  rw [mul_comm (a^q),← div_le_iff₀ (by positivity),← Real.div_rpow (abs_nonneg _) ha'.le]
  have hx : |x|/a ≤ 2*max |x-y| (|y|/a) := by
    have h : |x| ≤ |x-y|+|y| := by simpa using abs_add_le (x-y) y
    refine (div_le_div_of_nonneg_right h ha'.le).trans ?_
    rw [add_div]
    linarith [div_le_self (abs_nonneg (x-y)) ha,le_max_left |x-y| (|y|/a),le_max_right |x-y| (|y|/a)]
  have h₀ : 0 ≤ max |x-y| (|y|/a) := le_trans (abs_nonneg _) (le_max_left _ _)
  have htwo : (2:ℝ)^q ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hqp.trans hp)).trans_eq (by norm_num)
  have h₁ := power_absorption |x-y| q p (abs_nonneg _) hq' hqp
  have h₂ := power_absorption (|y|/a) q 4 (by positivity) hq' (hqp.trans hp)
  rw [Real.rpow_ofNat,div_pow,Even.pow_abs (by decide : Even 4)] at h₂
  refine (Real.rpow_le_rpow (by positivity) hx hq').trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₀]
  refine mul_le_mul htwo ?_ (Real.rpow_nonneg h₀ _) (by norm_num)
  rcases le_total |x-y| (|y|/a) with h|h
  · rw [max_eq_right h]
    linarith [Real.rpow_nonneg (abs_nonneg (x-y)) p]
  rw [max_eq_left h]
  linarith [show 0 ≤ y^4/a^4 by positivity]

set_option maxHeartbeats 600000 in
theorem fixed_cap_centered_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (V J : Ω → ℝ) (m p : ℝ)
    (hm : 1 ≤ m) (hp : 2 ≤ p) (hp' : p ≤ 4) (hJ : Measurable J)
    (hi : Integrable (fun x => |J x-V x|^p) μ)
    (he : (∫ x, |J x-V x|^p ∂μ) ≤ 1)
    (hv : Integrable (fun x => (V x)^4) μ)
    (h₄ : (∫ x, (V x)^4 ∂μ) ≤ 48*Real.exp 4*m^2) :
    let C := (32*(3+48*Real.exp 4))^2
    let b := ∫ x, J x ∂μ
    (∫ x, (J x-b)^2 ∂μ) ≤ C*m ∧ (∫ x, |J x-b|^p ∂μ)^(2/p) ≤ C*m := by
  intro C b
  let a := Real.sqrt m
  have ha : 1 ≤ a := by simpa [a] using Real.sqrt_le_sqrt hm
  have ha' : 0 < a := by linarith
  have ha₂ : a^2 = m := Real.sq_sqrt (by linarith)
  have ha₄ : a^4 = m^2 := by rw [← ha₂]; ring
  let D := 16*(3+48*Real.exp 4)
  have hD : 1 ≤ D := by unfold D; linarith [Real.exp_pos 4]
  have hq (q : ℝ) (h₁ : 1 ≤ q) (h₂ : q ≤ p) :
      (∫ x, |J x|^q ∂μ) ≤ a^q*D := by
    have hj : Integrable (fun x => 2+|J x-V x|^p) μ := (integrable_const (μ := μ) (2:ℝ)).add hi
    have hk := hv.div_const (a^4)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (((hj.add hk).const_mul 16).const_mul (a^q)) (ae_of_all _ fun x =>
        cap_point_bound (J x) (V x) a p q ha h₁ h₂ hp')).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_const_mul,integral_add hj hk,integral_add (integrable_const _) hi,
      integral_const,probReal_univ,one_smul,integral_div,ha₄]
    have hm' : 0 < m := by linarith
    have hl := (div_le_iff₀ (show 0 < m^2 by positivity)).mpr h₄
    unfold D
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by positivity)
  have hb : |b| ≤ a*D := abs_integral_le_integral_abs.trans (by simpa using hq 1 le_rfl (by linarith))
  have hc (q : ℝ) (h₁ : 1 ≤ q) (h₂ : q ≤ p) :
      (∫ x, |J x-b|^q ∂μ)^(2/q) ≤ C*m := by
    have hpos : 0 < q := by linarith
    have hraw : (∫ x, |J x|^q ∂μ)^(1/q) ≤ a*D := by
      refine (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (hq q h₁ h₂) (by positivity : 0 ≤ 1/q)).trans ?_
      rw [Real.mul_rpow (by positivity) (by linarith : 0 ≤ D),← Real.rpow_mul ha'.le,
        show q*(1/q) = 1 by field_simp,Real.rpow_one]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hD
        ((div_le_one hpos).mpr h₁)).trans_eq (Real.rpow_one _)) ha'.le
    have h := measured_power_norm_recenter (μ := μ) J hJ q 0 b h₁
    simp only [sub_zero,zero_sub,abs_neg] at h
    have h' := h.trans (add_le_add hraw hb)
    have hn : 0 ≤ ∫ x, |J x-b|^q ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hs := pow_le_pow_left₀ (Real.rpow_nonneg hn _) h' 2
    rw [← Real.rpow_natCast,← Real.rpow_mul hn,show 1/q*(↑(2:ℕ):ℝ) = 2/q by push_cast; ring] at hs
    exact hs.trans_eq (by unfold C D; rw [← ha₂]; ring)
  exact ⟨by simpa [Real.rpow_two] using hc 2 (by norm_num) hp,hc p (by linarith) le_rfl⟩
end WindowMerge

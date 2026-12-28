module

public import Chord.KernelMomentBounds
public import Chord.TiltJIntegrable

@[expose] public section

/-! Uniform domination of the finite chord weight near an interior
point of its parameter domain. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem curveWeight_le_of_parameter_shift (d : ℕ) (m m' δ δ' s : ℝ)
    {V V' a : ℝ} (hV : 0 ≤ V) (ha : a ∈ Ioc (0 : ℝ) 1) (hV' : a*V ≤ V') :
    curveWeight d m' δ' V' s ≤
      (a⁻¹)^(d+1)*Real.exp ((|δ'-δ|+((d : ℝ)+2)*|m'-m|)*|s|)*curveWeight d m δ V s := by
  let C := a*Real.exp (-|m'-m| *|s|)
  let N := curveDenominator d m V s
  let N' := curveDenominator d m' V' s
  have hg := g_nonneg m s
  have hg' := g_nonneg m' s
  have ha₀ := ha.1
  have hV₀' := (mul_nonneg ha₀.le hV).trans hV'
  have hC : 0 < C := mul_pos ha₀ (Real.exp_pos _)
  have hC₁ : C ≤ 1 :=
    (mul_le_of_le_one_right ha₀.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (abs_nonneg _)) (abs_nonneg _)))).trans ha.2
  have hN := curveDenominator_pos d m s hV
  have hN' := curveDenominator_pos d m' s hV₀'
  have hNN : C*N ≤ N' := by
    unfold N N' curveDenominator
    rw [mul_add,mul_one]
    apply add_le_add hC₁
    have hL := mul_le_mul (div_le_div_of_nonneg_right hV' (Nat.cast_nonneg d))
      (g_ge_mean_shift m m' s) (mul_nonneg (Real.exp_pos _).le hg) (div_nonneg hV₀' (Nat.cast_nonneg _))
    change C*(V/(d : ℝ)*g m s) ≤ _
    convert hL using 1
    unfold C
    ring
  have hExp : Real.exp ((1-m'-δ')*s) ≤
      Real.exp ((|m'-m|+|δ'-δ|)*|s|)*Real.exp ((1-m-δ)*s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := neg_abs_le ((m'-m)*s)
    have h₂ := (neg_abs_le ((δ'-δ)*s))
    rw [abs_mul] at h₁ h₂
    nlinarith only [h₁,h₂]
  have hNp := pow_pos (mul_pos hC hN) (d+1)
  have hBound : curveWeight d m' δ' V' s ≤
      Real.exp ((|m'-m|+|δ'-δ|)*|s|)*Real.exp ((1-m-δ)*s)/(C*N)^(d+1) := by
    unfold curveWeight
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hNp
      (pow_le_pow_left₀ (mul_pos hC hN).le hNN _) |>.trans
        (div_le_div_of_nonneg_right hExp hNp.le)
  apply hBound.trans_eq
  change _ = (a⁻¹)^(d+1)*_*(Real.exp ((1-m-δ)*s)/N^(d+1))
  unfold C
  rw [mul_pow,mul_pow,← Real.exp_nat_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, ← Real.exp_neg]
  have he : Real.exp ((|m'-m|+|δ'-δ|)*|s|)*Real.exp (-(((d+1 : ℕ) : ℝ)*(-|m'-m| *|s|))) =
      Real.exp ((|δ'-δ|+((d : ℝ)+2)*|m'-m|)*|s|) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (a⁻¹)^(d+1)*
          (Real.exp ((|m'-m|+|δ'-δ|)*|s|)*Real.exp (-(((d+1 : ℕ) : ℝ)*(-|m'-m| *|s|))))*
          (Real.exp ((1-m-δ)*s)*(N^(d+1))⁻¹) := by
      rw [inv_pow]
      ring
    _ = _ := by simp only [he, inv_pow]

private theorem integrableOn_curveWeight_pos {d : ℕ} {m δ V : ℝ} (hm : m < 1)
    (hV : 0 < V/(d : ℝ)) (hδ : -(d : ℝ)*(1-m) < δ) :
    IntegrableOn (curveWeight d m δ V) (Ioi 0) := by
  have ha : 0 < 1-m := sub_pos.mpr hm
  have h := integrableOn_halfKernel_power (d := d+1) ha.le hV
    (show 1-m-δ < ((d+1 : ℕ) : ℝ)*(1-m) by push_cast; nlinarith only [hδ])
  have he (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : curveWeight d m δ V s =
      ((V/(d : ℝ))⁻¹)*(V/(d : ℝ)*Real.exp ((1-m-δ)*s)/(1+V/(d : ℝ)*halfKernel (1-m) s)^(d+1)) := by
    unfold curveWeight curveDenominator
    rw [halfKernel_eq_g_pos]
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  apply IntegrableOn.congr_fun (h.const_mul (V/(d : ℝ))⁻¹) _ measurableSet_Ioi
  exact fun s hs => (he s hs).symm

private theorem integrableOn_curveWeight_neg {d : ℕ} {m δ V : ℝ} (hm : 0 < m)
    (hV : 0 < V/(d : ℝ)) (hδ : δ < 1+(d : ℝ)*m) :
    IntegrableOn (fun s => curveWeight d m δ V (-s)) (Ioi 0) := by
  have h := integrableOn_halfKernel_power (d := d+1) hm.le hV
    (show m+δ-1 < ((d+1 : ℕ) : ℝ)*m by push_cast; nlinarith only [hδ])
  have he (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : curveWeight d m δ V (-s) =
      ((V/(d : ℝ))⁻¹)*(V/(d : ℝ)*Real.exp ((m+δ-1)*s)/(1+V/(d : ℝ)*halfKernel m s)^(d+1)) := by
    unfold curveWeight curveDenominator
    rw [halfKernel_eq_g_neg,show (1-m-δ)*(-s)=(m+δ-1)*s by ring]
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  apply IntegrableOn.congr_fun (h.const_mul (V/(d : ℝ))⁻¹) _ measurableSet_Ioi
  exact fun s hs => (he s hs).symm

theorem integrableOn_curveWeight_pos_exponential_moment {d : ℕ} {m δ V θ : ℝ}
    (hm : m < 1) (hV : 0 < V/(d : ℝ)) (hδ : -(d : ℝ)*(1-m) < δ-θ) :
    IntegrableOn (fun s => Real.exp (θ*s)*curveWeight d m δ V s) (Ioi 0) := by
  have he (s : ℝ) : Real.exp (θ*s)*curveWeight d m δ V s = curveWeight d m (δ-θ) V s := by
    unfold curveWeight
    rw [← mul_div_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact integrableOn_curveWeight_pos hm hV hδ

theorem integrableOn_curveWeight_neg_exponential_moment {d : ℕ} {m δ V θ : ℝ}
    (hm : 0 < m) (hV : 0 < V/(d : ℝ)) (hδ : δ+θ < 1+(d : ℝ)*m) :
    IntegrableOn (fun s => Real.exp (θ*s)*curveWeight d m δ V (-s)) (Ioi 0) := by
  have he (s : ℝ) : Real.exp (θ*s)*curveWeight d m δ V (-s) = curveWeight d m (δ+θ) V (-s) := by
    unfold curveWeight
    rw [← mul_div_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact integrableOn_curveWeight_neg hm hV hδ

end Chord.AnalyticKernel

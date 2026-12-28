module

public import Chord.ChordCurveDomination
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Explicit exponential decay on both half-lines, including a
polynomial factor. -/

open Filter Set Real
open scoped Topology

namespace Chord.AnalyticKernel

private theorem halfKernel_weight_tail {d : ℕ} {α β v t : ℝ}
    (ha : 0 ≤ α) (hv : 0 < v) (ht : 2 ≤ t) :
    let C := v*(1-exp (-1))*exp (-α)
    exp (β*t)/(1+v*halfKernel α t)^(d+1) ≤
      (C^(d+1))⁻¹*exp ((β-((d+1 : ℕ) : ℝ)*α)*t) := by
  intro C
  have hC : 0 < C :=
    mul_pos (mul_pos hv (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))) (exp_pos _)
  have h₁ := mul_le_mul_of_nonneg_left (halfKernel_exp_lower ha ht) hv.le
  have h₂ : C*exp (α*t) ≤ 1+v*halfKernel α t := by
    have hEq : C*exp (α*t) = v*((1-exp (-1))*exp (-α)*exp (α*t)) := by dsimp [C]; ring
    rw [hEq]
    linarith only [h₁]
  have hP : 0 < C*exp (α*t) := mul_pos hC (exp_pos _)
  have h := div_le_div_of_nonneg_left (exp_pos (β*t)).le (pow_pos hP _)
    (pow_le_pow_left₀ hP.le h₂ (d+1))
  apply h.trans_eq
  rw [mul_pow,← exp_nat_mul,div_mul_eq_div_div,div_right_comm,← exp_sub]
  have hE : β*t-((d+1 : ℕ) : ℝ)*(α*t) = (β-((d+1 : ℕ) : ℝ)*α)*t := by ring
  rw [hE,div_eq_mul_inv,mul_comm]

theorem curveWeight_tail_exp {d : ℕ} {m δ V t : ℝ} (hV : 0 < V/(d : ℝ))
    (hm : m ∈ Icc (0 : ℝ) 1) (ht : 2 ≤ t) (pos : Bool) :
    let α := if pos then 1-m else m
    let β := if pos then 1-m-δ else m+δ-1
    let σ := if pos then t else -t
    let C := (V/(d : ℝ))*(1-exp (-1))*exp (-α)
    0 < C ∧ curveWeight d m δ V σ ≤
      (C^(d+1))⁻¹*exp ((β-((d+1 : ℕ) : ℝ)*α)*t) := by
  intro α β σ C
  have hα : 0 ≤ α := by cases pos <;> simp [α,hm.1,sub_nonneg.mpr hm.2]
  have hC : 0 < C :=
    mul_pos (mul_pos hV (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))) (exp_pos _)
  refine ⟨hC,?_⟩
  have h := halfKernel_weight_tail (d := d) (β := β) hα hV ht
  change _ ≤ (C^(d+1))⁻¹*exp ((β-((d+1 : ℕ) : ℝ)*α)*t) at h
  convert h using 1
  cases pos
  · simp only [σ,α,β,Bool.false_eq_true,ite_false,curveWeight,curveDenominator,halfKernel_eq_g_neg]
    congr 2
    ring
  · simp only [σ,α,β,ite_true,curveWeight,curveDenominator,halfKernel_eq_g_pos]

theorem tendsto_pow_curveWeight_halfLine_zero {d : ℕ} {m δ V : ℝ} (pos : Bool)
    (hm : m ∈ Icc (0 : ℝ) 1) (hV : 0 < V/(d : ℝ))
    (hδp : -(d : ℝ)*(1-m) < δ) (hδn : δ < 1+(d : ℝ)*m) (k : ℕ) :
    Tendsto (fun t : ℝ => t^k*curveWeight d m δ V (if pos then t else -t)) atTop (𝓝 0) := by
  let α := if pos then 1-m else m
  let β := if pos then 1-m-δ else m+δ-1
  let γ := ((d+1 : ℕ) : ℝ)*α-β
  let C := (V/(d : ℝ))*(1-exp (-1))*exp (-α)
  have hγ : 0 < γ := by
    unfold γ α β
    cases pos <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      push_cast <;> linarith only [hδp,hδn]
  have hPow : Tendsto (fun t : ℝ => t^k*exp (-(γ*t))) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hγ)
    have h' := h.const_mul (γ^k)⁻¹
    have he (t : ℝ) : (γ^k)⁻¹*((γ*t)^k*exp (-(γ*t))) = t^k*exp (-(γ*t)) := by
      rw [mul_pow,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (pow_pos hγ _).ne',one_mul]
    simpa only [Function.comp_apply,id_eq,he,mul_zero] using h'
  have hv₀ : 0 ≤ V := by
    rcases div_pos_iff.mp hV with ⟨h,_⟩ | ⟨_,h⟩
    · exact h.le
    · exact ((Nat.cast_nonneg d).not_gt h).elim
  have hMax := hPow.const_mul (C^(d+1))⁻¹
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hMax)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    exact mul_nonneg (pow_nonneg (by linarith only [ht]) _) (curveWeight_pos d m δ _ hv₀).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have h := (curveWeight_tail_exp (δ := δ) hV hm ht pos).2
    change curveWeight d m δ V (if pos then t else -t) ≤
      (C^(d+1))⁻¹*exp ((β-((d+1 : ℕ) : ℝ)*α)*t) at h
    have he : (β-((d+1 : ℕ) : ℝ)*α)*t = -(γ*t) := by dsimp [γ]; ring
    rw [he] at h
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith only [ht]) _)).trans_eq (by ring)

end Chord.AnalyticKernel

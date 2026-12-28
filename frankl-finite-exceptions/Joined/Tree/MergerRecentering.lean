module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Joined.Tree.RepairMoment

@[expose] public section

open Finset

namespace WindowTree

/-- Recenter the raw high power using the actual mean error. The
variance enters the squared norm with an additive absolute charge. -/
theorem merger_recentered_power {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ)
    (h μ α η M T V : ℝ) (hh : 2 ≤ h) (hα : 0 ≤ α) (hη : 0 < η)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hraw : (∑ x, w x*|f x-μ|^h) ≤ (1+α)*(M+T)+24*V^(h/2 : ℝ))
    (hmean : |(∑ x, w x*f x)-μ| ≤ η*Real.sqrt (M^(2/h : ℝ)+T^(2/h : ℝ))) :
    (centeredPowerNorm univ w h f)^2 ≤
      (1+η)*(1+α+η)*(M^(2/h : ℝ)+T^(2/h : ℝ))+(1+η)*24^(2/h : ℝ)*V := by
  let k := 2/h
  let H := M^k+T^k
  let U := ∑ x, w x*|f x-μ|^h
  let u := U^(1/h : ℝ)
  let d := |(∑ x, w x*f x)-μ|
  have hh₀ : 0 < h := by linarith
  have hk₀ : 0 < k := by dsimp only [k]; positivity
  have hk₁ : k ≤ 1 := (div_le_one hh₀).mpr hh
  have hU : 0 ≤ U := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hu : 0 ≤ u := Real.rpow_nonneg hU _
  have hd : 0 ≤ d := abs_nonneg _
  have hH : 0 ≤ H := add_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg hT _)
  have hp (t : ℝ) (ht : 0 ≤ t) : (t^(1/h : ℝ))^2 = t^k := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht]
    congr 1
    dsimp only [k]
    push_cast
    ring
  have hpow : u^2 ≤ (1+α)*H+24^k*V := by
    dsimp only [u]
    rw [hp U hU]
    have hA : 0 ≤ (1+α)*(M+T) := by positivity
    have hB : 0 ≤ 24*V^(h/2 : ℝ) := by positivity
    have hα' : (1+α)^k ≤ 1+α :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+α) hk₁).trans_eq (Real.rpow_one _)
    refine (Real.rpow_le_rpow hU hraw hk₀.le).trans
      ((Real.rpow_add_le_add_rpow hA hB hk₀.le hk₁).trans ?_)
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+α) (add_nonneg hM hT),
      Real.mul_rpow (by norm_num : 0 ≤ (24:ℝ)) (Real.rpow_nonneg hV _),← Real.rpow_mul hV,
      show (h/2)*k = 1 by dsimp only [k]; field_simp,Real.rpow_one]
    exact add_le_add (mul_le_mul hα'
      (Real.rpow_add_le_add_rpow hM hT hk₀.le hk₁)
      (Real.rpow_nonneg (add_nonneg hM hT) _) (by positivity)) le_rfl
  have hd' : d^2 ≤ η^2*H := by
    have hb : d ≤ η*Real.sqrt H := hmean
    calc
      _ ≤ (η*Real.sqrt H)^2 := pow_le_pow_left₀ hd hb 2
      _ = _ := by rw [mul_pow,Real.sq_sqrt hH]
  have hc : centeredPowerNorm univ w h f ≤ u+d := by
    simpa only [centeredPowerNorm,weightedPowerNorm,u,U,d,abs_sub_comm] using
      weighted_power_recenter univ w f h μ (∑ x, w x*f x) (by linarith) (fun x _ => hw x) hn
  have hc₀ : 0 ≤ centeredPowerNorm univ w h f := by
    unfold centeredPowerNorm weightedPowerNorm
    exact Real.rpow_nonneg (sum_nonneg fun x _ => mul_nonneg (hw x)
      (Real.rpow_nonneg (abs_nonneg _) _)) _
  have hcross : 2*u*d ≤ η*u^2+(1/η)*d^2 := by
    have he : η*u^2+1/η*d^2 = (η^2*u^2+d^2)/η := by field_simp
    rw [he]
    exact (le_div_iff₀ hη).mpr (by nlinarith only [sq_nonneg (η*u-d)])
  calc
    _ ≤ (u+d)^2 := pow_le_pow_left₀ hc₀ hc 2
    _ ≤ (1+η)*u^2+(1+1/η)*d^2 := by nlinarith only [hcross]
    _ ≤ (1+η)*((1+α)*H+24^k*V)+(1+1/η)*(η^2*H) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity))
        (mul_le_mul_of_nonneg_left hd' (by positivity))
    _ = _ := by
      change _ = (1+η)*(1+α+η)*H+(1+η)*24^k*V
      field_simp
      ring

end WindowTree

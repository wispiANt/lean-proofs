module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000


/-- The finite weighted Lᵖ seminorm. -/
noncomputable def weightedPowerNorm {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (p : ℝ)
    (f : Ω → ℝ) : ℝ :=
  (∑ x ∈ S, w x*|f x|^p)^(1/p)

/-- The finite weighted Lᵖ norm about the mean. -/
noncomputable def centeredPowerNorm {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (p : ℝ)
    (f : Ω → ℝ) : ℝ :=
  weightedPowerNorm S w p (fun x => f x - ∑ y ∈ S, w y*f y)

section
variable {Ω : Type*}
private theorem weighted_minkowski (S : Finset Ω) (w f g : Ω → ℝ) (p : ℝ)
    (hp : 1 ≤ p) (hw : ∀ x ∈ S, 0 ≤ w x) :
    weightedPowerNorm S w p (fun x => f x+g x) ≤
      weightedPowerNorm S w p f + weightedPowerNorm S w p g := by
  let H x := (w x)^(1/p : ℝ)
  have hP : 0 < p := by linarith
  have hscale (z : Ω → ℝ) (x : Ω) (hx : x ∈ S) :
      |H x*z x|^p = w x*|z x|^p := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw x hx) _),
      Real.mul_rpow (Real.rpow_nonneg (hw x hx) _) (abs_nonneg _)]
    rw [← Real.rpow_mul (hw x hx), one_div_mul_cancel hP.ne', Real.rpow_one]
  have h := Real.Lp_add_le S (fun x => H x*f x) (fun x => H x*g x) hp
  simp_rw [← mul_add] at h
  unfold weightedPowerNorm
  rwa [sum_congr rfl (fun x hx => hscale (fun x => f x+g x) x hx),
    sum_congr rfl (fun x hx => hscale f x hx),
    sum_congr rfl (fun x hx => hscale g x hx)] at h

private theorem weighted_constant_norm (S : Finset Ω) (w : Ω → ℝ) (p c : ℝ)
    (hp : 0 < p) (hnorm : ∑ x ∈ S, w x = 1) :
    weightedPowerNorm S w p (fun _ => c) = |c| := by
  unfold weightedPowerNorm
  rw [← sum_mul,hnorm,one_mul,← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Change the center of a finite normalized power norm. -/
theorem weighted_power_recenter (S : Finset Ω) (w f : Ω → ℝ) (h : ℝ) (μ ν : ℝ)
    (hh : 1 ≤ h) (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1) :
    weightedPowerNorm S w h (fun x => f x-ν) ≤ weightedPowerNorm S w h (fun x => f x-μ)+|μ-ν| := by
  have he : (fun x => f x-μ+(μ-ν)) = (fun x => f x-ν) := by funext x; ring
  have hb := weighted_minkowski S w (fun x => f x-μ) (fun _ => μ-ν) h hh hw
  rw [he,weighted_constant_norm S w h (μ-ν) (by linarith) hn] at hb
  exact hb

end

theorem finite_power_increase {Ω : Type*} (S : Finset Ω) (w G V : Ω → ℝ) (M p : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hu : ∑ x ∈ S, w x = 1) (hp : 1 ≤ p) (hM : 0 < M)
    (hd : ∀ x ∈ S, 0 ≤ G x-V x ∧ G x-V x ≤ M) :
    let m := ∑ x ∈ S, w x*(G x-V x)
    (centeredPowerNorm S w p V)^2 ≤ (15/13 : ℝ)*(centeredPowerNorm S w p G)^2 +
      30*(M^(p-1)*m)^(2/p) := by
  intro m
  have hp' : 0 < p := by linarith
  have hm : 0 ≤ m := sum_nonneg fun x hx => mul_nonneg (hw x hx) (hd x hx).1
  have hm' : m ≤ M := by
    refine le_trans (b := ∑ x ∈ S, w x*M)
      (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hd x hx).2 (hw x hx)) ?_
    rw [← sum_mul,hu,one_mul]
  let A := (M^(p-1)*m)^(1/p)
  have ha : m ≤ A := by
    rw [show m = (m^p)^(1/p) by rw [← Real.rpow_mul hm,mul_one_div_cancel hp'.ne',Real.rpow_one]]
    unfold A
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [show m^p = m^(p-1)*m by rw [← sub_add_cancel p (1:ℝ),Real.rpow_add' hm (by linarith : p-1+1 ≠ 0),Real.rpow_one,sub_add_cancel]]
    gcongr
  have hd' : weightedPowerNorm S w p (fun x => V x-G x) ≤ A := by
    unfold weightedPowerNorm A
    refine Real.rpow_le_rpow (sum_nonneg fun x hx => mul_nonneg (hw x hx) (by positivity)) ?_
      (by positivity)
    unfold m
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := hd x hx
    rw [abs_sub_comm,abs_of_nonneg h₁,mul_left_comm (M^(p-1))]
    apply mul_le_mul_of_nonneg_left _ (hw x hx)
    rw [show (G x-V x)^p = (G x-V x)^(p-1)*(G x-V x) by
      rw [← sub_add_cancel p (1:ℝ),Real.rpow_add' h₁ (by linarith : p-1+1 ≠ 0),Real.rpow_one,sub_add_cancel]]
    gcongr
  have hnorm : centeredPowerNorm S w p V ≤ centeredPowerNorm S w p G + 2*A := by
    let μ := ∑ x ∈ S, w x*G x
    let ν := ∑ x ∈ S, w x*V x
    have he : μ-ν = m := by simp only [μ,ν,m,mul_sub,sum_sub_distrib]
    have ht := weighted_minkowski S w (fun x => G x-μ) (fun x => V x-G x) p hp hw
    rw [show (fun x => G x-μ+(V x-G x)) = (fun x => V x-μ) by funext x; ring] at ht
    refine (weighted_power_recenter S w V p μ ν hp hw hu).trans ?_
    rw [he,abs_of_nonneg hm]
    exact (add_le_add (ht.trans (add_le_add le_rfl hd')) ha).trans_eq (by
      unfold centeredPowerNorm μ; ring)
  have hn : 0 ≤ centeredPowerNorm S w p V :=
    Real.rpow_nonneg (sum_nonneg fun x hx => mul_nonneg (hw x hx) (by positivity)) _
  have ha' : (M^(p-1)*m)^(2/p) = A^2 := by
    unfold A
    rw [← Real.rpow_two,← Real.rpow_mul (by positivity : 0 ≤ M^(p-1)*m)]
    ring_nf
  rw [ha']
  nlinarith only [pow_le_pow_left₀ hn hnorm 2,sq_nonneg (centeredPowerNorm S w p G-13*A)]

end Window.Pairs

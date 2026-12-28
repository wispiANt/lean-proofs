module

public import Joined.FinitePowerIncrease

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def finiteEnergy {Ω : Type*} (S : Finset Ω) (w G : Ω → ℝ) (h c : ℝ) :=
  (centeredPowerNorm S w (↑(2:ℕ) : ℝ) G)^2 + c*(centeredPowerNorm S w h G)^2

theorem finite_energy_increase {Ω : Type*} (S : Finset Ω) (w G V : Ω → ℝ)
    (M h c left right : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hu : ∑ x ∈ S, w x = 1) (hh : 2 ≤ h) (hM : 0 < M)
    (hc : 0 ≤ c) (hc' : c ≤ 1/45)
    (hd : ∀ x ∈ S, 0 ≤ G x-V x ∧ G x-V x ≤ M)
    (hg : finiteEnergy S w G h c ≤ (13/10 : ℝ)*(left+right)) :
    let m := ∑ x ∈ S, w x*(G x-V x)
    finiteEnergy S w V h c ≤ (3/2 : ℝ)*(left+right) +
      (92/3 : ℝ)*(M^(h-1)*m)^(2/h) := by
  intro m
  have hh' : 0 < h := by linarith
  have hm : 0 ≤ m := sum_nonneg fun x hx => mul_nonneg (hw x hx) (hd x hx).1
  have hm' : m ≤ M := by
    refine le_trans (b := ∑ x ∈ S, w x*M)
      (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hd x hx).2 (hw x hx)) ?_
    rw [← sum_mul,hu,one_mul]
  let A := (M^(h-1)*m)^(2/h)
  have hA : 0 ≤ A := by unfold A; positivity
  have hloss : M*m ≤ A := by
    have ht := Real.self_le_rpow_of_le_one (div_nonneg hm hM.le)
      ((div_le_one hM).mpr hm') ((div_le_one hh').mpr hh)
    calc
      M*m = M^2*(m/M) := by field_simp
      _ ≤ M^2*(m/M)^(2/h) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = A := by
        have he : M^(h-1)*m = M^h*(m/M) := by rw [Real.rpow_sub hM,Real.rpow_one]; ring
        unfold A
        rw [he,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hM.le,
          show h*(2/h) = 2 by field_simp,Real.rpow_two]
  have ht := finite_power_increase S w G V M 2 hw hu (by norm_num) hM hd
  have hp := finite_power_increase S w G V M h hw hu (by linarith) hM hd
  norm_num [finiteEnergy] at hg ht ⊢
  have hcA := mul_le_mul_of_nonneg_right hc' hA
  have hhN := mul_le_mul_of_nonneg_left hp hc
  unfold A m at *
  linarith only [ht,hhN,hg,hcA,hloss]

end Window.Pairs

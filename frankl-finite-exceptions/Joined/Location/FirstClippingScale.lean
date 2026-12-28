module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Location.LocationEndChoice
public import Joined.Location.LocationEndGainLimit

@[expose] public section

namespace Window.Location

open Filter Asymptotics
open scoped Topology

/-- The benchmark objective is bounded away from zero after scaling
by the square root of the slice cardinality. -/
theorem location_benchmark_scale_lower {s : Sequence} (hs : s.Base) (hCase : LocationCase s) :
    ∀ᶠ i in atTop, (1/150:ℝ) ≤ (s.params i).locationZ*√((s.params i).d:ℝ) := by
  filter_upwards [location_lam_eventually_above_two_thirds hCase,
    location_parameters_positive hs hCase,(parameter_growth hs).2.eventually_gt_atTop 0] with i hl hAB hd
  let a := s.params i
  have hA : (1/300:ℝ) ≤ a.locationA := by unfold Parameters.locationA; linarith
  have hB := hA.trans hAB.2
  have hD : (0:ℝ) < a.d := by exact_mod_cast hd
  have hMul : (1/300:ℝ)*(1/300:ℝ) ≤ a.locationA*a.locationB :=
    mul_le_mul hA hB (by norm_num) hAB.1.le
  change (1/150:ℝ) ≤ 2*√(a.locationA*a.locationB/(a.d:ℝ))*√(a.d:ℝ)
  rw [mul_assoc,← Real.sqrt_mul (by positivity),
    div_mul_cancel₀ _ hD.ne']
  have h := Real.sqrt_le_sqrt hMul
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/300),← sq,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/300)] at h
  linarith only [h]

/-- The first clipping scale grows, while its relative width vanishes. -/
theorem first_clipping_scale {b : ℕ → ℝ} {d : ℕ → ℕ}
    (hb : Tendsto b atTop (𝓝 0)) (hPos : ∀ᶠ i in atTop, 0 < b i ∧ 0 < d i)
    (hLower : ∀ᶠ i in atTop, (1/150:ℝ) ≤ b i*√(d i:ℝ)) :
    Tendsto (fun i => (b i)^(-(1/4):ℝ)) atTop atTop ∧
      Tendsto (fun i => (b i)^(-(1/4):ℝ)/(d i:ℝ)) atTop (𝓝 0) := by
  have hInv : Tendsto (fun i => (b i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hb,hPos.mono fun _ hi => hi.1⟩)
  constructor
  · have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hInv
    apply h.congr'
    filter_upwards [hPos] with i hi
    change ((b i)⁻¹)^(1/4:ℝ) = (b i)^(-(1/4):ℝ)
    rw [Real.inv_rpow hi.1.le,Real.rpow_neg hi.1.le]
  · have hPow : Tendsto (fun i => (b i)^(7/4:ℝ)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const (0:ℝ) (7/4:ℝ)
        (Or.inr (by norm_num))).tendsto.comp hb
      change Tendsto (fun i => (b i)^(7/4:ℝ)) atTop (𝓝 ((0:ℝ)^(7/4:ℝ))) at h
      rwa [Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)] at h
    refine squeeze_zero' (g := fun i => 22500*(b i)^(7/4:ℝ))
      (hPos.mono fun i hi => div_nonneg (Real.rpow_nonneg hi.1.le _) (by positivity))
      ?_ ?_
    · filter_upwards [hPos,hLower] with i hi hl
      have hd : (0:ℝ) < d i := by exact_mod_cast hi.2
      have hx : (0:ℝ) ≤ b i*√(d i:ℝ) := by positivity
      have hSq := mul_le_mul hl hl (by norm_num : (0:ℝ) ≤ 1/150) hx
      rw [show (b i*√(d i:ℝ))*(b i*√(d i:ℝ)) = (b i)^2*(√(d i:ℝ))^2 by ring,
        Real.sq_sqrt hd.le] at hSq
      have hRec : (d i:ℝ)⁻¹ ≤ 22500*(b i)^2 := by
        rw [← one_div]
        apply (div_le_iff₀ hd).2
        nlinarith only [hSq]
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hRec (Real.rpow_nonneg hi.1.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_natCast (b i) 2, ← Real.rpow_add hi.1]
      norm_num
    · simpa only [mul_zero] using hPow.const_mul 22500

end Window.Location

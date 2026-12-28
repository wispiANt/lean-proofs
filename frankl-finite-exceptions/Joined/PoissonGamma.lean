module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Joined.GammaBound

@[expose] public section

/-! The two gamma integrals and the final scalar comparison in §5.1. -/

open Set MeasureTheory

noncomputable section

namespace Diffuse

private def gammaDensity (ρ x : ℝ) : ℝ := x ^ ρ * Real.exp (-x)

private theorem gammaDensity_integrable (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IntegrableOn (gammaDensity ρ) (Ioi 0) := by
  change IntegrableOn (fun z : ℝ => z ^ ρ * Real.exp (-z)) (Ioi 0)
  simpa [mul_comm, add_sub_cancel_right] using
    (Real.GammaIntegral_convergent (show 0 < ρ + 1 by positivity))

private theorem gamma_affine_upper (V ρ : ℝ) (hV : 0 < V) :
    (∫ z in Ioi (0 : ℝ), (1 + z / V) ^ ρ * Real.exp (-z)) =
      (Real.exp V / V ^ ρ) * ∫ x in Ioi V, gammaDensity ρ x := by
  have him : (fun z : ℝ => z + V) '' Ioi 0 = Ioi V := by
    rw [image_add_const_Ioi, zero_add]
  have hchange := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun z : ℝ => z + V) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id x).add_const V).hasDerivWithinAt)
    (fun _ _ _ _ h => add_right_cancel h) (gammaDensity ρ)
  simp only [him, abs_one, one_smul] at hchange
  rw [hchange, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hz₀ : 0 < z := hz
  dsimp only
  rw [show 1 + z / V = (z + V) / V by field_simp; ring,
    Real.div_rpow (by positivity) hV.le]
  unfold gammaDensity
  calc
    _ = (z + V) ^ ρ / V ^ ρ * (Real.exp V * Real.exp (-(z + V))) := by
      rw [← Real.exp_add, show V + -(z + V) = -z by ring]
    _ = _ := by ring

private theorem gamma_affine_lower (V ρ : ℝ) (hV : 0 < V) :
    (∫ z in Ioo (0 : ℝ) V, (1 - z / V) ^ ρ * Real.exp z) =
      (Real.exp V / V ^ ρ) * ∫ x in Ioo (0 : ℝ) V, gammaDensity ρ x := by
  have him : (fun z : ℝ => V - z) '' Ioo 0 V = Ioo 0 V := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩
    · intro hx
      exact ⟨V - x, ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩, by ring⟩
  have hchange := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) V)
    (f := fun z : ℝ => V - z) measurableSet_Ioo
    (fun x _ => ((hasDerivAt_id x).const_sub V).hasDerivWithinAt)
    (fun x _ y _ h => by change V - x = V - y at h; linarith) (gammaDensity ρ)
  simp only [him, abs_neg, abs_one, one_smul] at hchange
  rw [hchange]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp only
  simp only [gammaDensity, show 1 - z / V = (V - z) / V by field_simp]
  rw [Real.div_rpow (sub_nonneg.mpr hz.2.le) hV.le]
  calc
    _ = ((V - z) ^ ρ / V ^ ρ) * (Real.exp V * Real.exp (-(V - z))) := by
      rw [← Real.exp_add, show V + -(V - z) = z by ring]
    _ = _ := by ring

private theorem gamma_mass_split (V ρ : ℝ) (hV : 0 ≤ V) (hρ : 0 ≤ ρ) :
    (∫ x in Ioo 0 V, gammaDensity ρ x) + (∫ x in Ioi V, gammaDensity ρ x) =
      Real.Gamma (ρ + 1) := by
  have h := gammaDensity_integrable ρ hρ
  rw [← integral_Ioc_eq_integral_Ioo, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi hV)), Ioc_union_Ioi_eq_Ioi hV,
    Real.Gamma_eq_integral (by positivity : 0 < ρ + 1)]
  simp [gammaDensity, mul_comm]

private theorem gammaTail_one (d : ℝ) : gammaTail 1 d = Real.exp (-d) := by
  simp only [gammaTail, sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, div_one]
  exact integral_exp_neg_Ioi d

/-- The pair of tilted mass comparisons gives the gamma bound, retaining
strictness when either tilted mass inequality is strict. -/
theorem poisson_gamma_step (V d p L : ℝ) (hd : 0 < d) (hdV : d ≤ V)
    (hL : 0 < L) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hupper : p / L ≤ ∫ z in Ioi (0 : ℝ), (1 + z / V) ^ (V - d) * Real.exp (-z))
    (hlower : (∫ z in Ioo (0 : ℝ) V, (1 - z / V) ^ (V - d) * Real.exp z) ≤ (1 - p) / L) :
    p ≤ gammaTail (V - d + 1) V ∧
      ((∫ z in Ioo (0 : ℝ) V, (1 - z / V) ^ (V - d) * Real.exp z) < (1 - p) / L →
        p < gammaTail (V - d + 1) V) := by
  let ρ := V - d
  let A := ∫ x in Ioi V, gammaDensity ρ x
  let B := ∫ x in Ioo (0 : ℝ) V, gammaDensity ρ x
  let C := Real.exp V / V ^ ρ
  have hV := hd.trans_le hdV
  have hρ : 0 ≤ ρ := sub_nonneg.mpr hdV
  have hC : 0 < C := by dsimp [C]; positivity
  have hG : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsum : B + A = Real.Gamma (ρ + 1) := gamma_mass_split V ρ hV.le hρ
  have h₁ : p ≤ (L * C) * A := by
    rw [gamma_affine_upper V ρ hV] at hupper
    have h := (div_le_iff₀ hL).mp hupper
    simpa only [mul_comm L, mul_assoc] using h
  have hgamma : gammaTail (ρ + 1) V = A / Real.Gamma (ρ + 1) := by
    simp [gammaTail, A, gammaDensity]
  have hm : 0 < L * C := mul_pos hL hC
  have hratio : p * (A + B) ≤ A := by
    rw [gamma_affine_lower V ρ hV] at hlower
    have h₂ : (L * C) * B ≤ 1 - p := by
      have h := (le_div_iff₀ hL).mp hlower
      simpa only [mul_comm L, mul_assoc] using h
    apply le_of_mul_le_mul_left _ hm
    nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp₁)]
  rw [hgamma]
  constructor
  · apply (le_div_iff₀ hG).mpr
    rwa [add_comm A B, hsum] at hratio
  · intro hstrict
    rw [gamma_affine_lower V ρ hV] at hstrict
    have h₂ : (L * C) * B < 1 - p := by
      have h := (lt_div_iff₀ hL).mp hstrict
      simpa only [mul_comm L, mul_assoc] using h
    apply (lt_div_iff₀ hG).mpr
    rw [← hsum]
    apply lt_of_mul_lt_mul_left _ hm.le
    nlinarith [mul_lt_mul_of_pos_left h₂ hp, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp₁)]

/-- For an extremizer in the range supplied by (5.2), the gamma comparison
forces variance equal to the threshold and excludes a strict lower-side
tilted mass comparison. -/
theorem poisson_gamma_extremizer (V d p L : ℝ) (hd : 0 < d) (hdV : d ≤ V)
    (hd₂ : d ≤ Real.log 2) (hL : 0 < L) (hp : Real.exp (-d) ≤ p) (hp₁ : p ≤ 1)
    (hupper : p / L ≤ ∫ z in Ioi (0 : ℝ), (1 + z / V) ^ (V - d) * Real.exp (-z))
    (hlower : (∫ z in Ioo (0 : ℝ) V, (1 - z / V) ^ (V - d) * Real.exp z) ≤ (1 - p) / L) :
    V = d ∧ p = Real.exp (-d) ∧
      (∫ z in Ioo (0 : ℝ) V, (1 - z / V) ^ (V - d) * Real.exp z) = (1 - p) / L := by
  obtain ⟨hq, hstrict⟩ := poisson_gamma_step V d p L hd hdV hL
    ((Real.exp_pos _).trans_le hp) hp₁ hupper hlower
  have heq : V = d := by
    by_contra h
    have hρ : 0 < V - d := sub_pos.mpr (lt_of_le_of_ne hdV (Ne.symm h))
    have hb := gamma_bound (V - d) d hρ hd hd₂
    rw [sub_add_cancel] at hb
    exact (not_lt_of_ge hp) (hq.trans_lt hb)
  have hq₀ : gammaTail (V - d + 1) V = Real.exp (-d) := by
    rw [heq, sub_self, zero_add, gammaTail_one]
  exact ⟨heq, hq.trans_eq hq₀ |>.antisymm hp,
    hlower.antisymm (le_of_not_gt fun h => (not_lt_of_ge hp) ((hstrict h).trans_eq hq₀))⟩

end Diffuse

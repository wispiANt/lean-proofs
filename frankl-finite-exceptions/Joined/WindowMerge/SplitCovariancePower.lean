module

public import Joined.WindowMerge.SplitKernelHolder

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace WindowMerge

noncomputable section

theorem split_covariance_interpolate (a b d ρ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) (hjoint : |d| ≤ ρ*Real.sqrt a*Real.sqrt b) (hmarg : |d| ≤ 2*a) :
    |d| ≤ Real.sqrt (2*ρ)*a^(3/4:ℝ)*b^(1/4:ℝ) := by
  have hA : (a^(3/4:ℝ))^2 = a*Real.sqrt a := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ha,Real.sqrt_eq_rpow,
      show (3/4:ℝ)*(2:ℕ)=1+1/2 by norm_num]
    by_cases h : a = 0
    · subst a
      rw [zero_mul]
      exact Real.zero_rpow (by norm_num)
    · rw [Real.rpow_add (lt_of_le_of_ne ha (Ne.symm h)),Real.rpow_one]
  have hB : (b^(1/4:ℝ))^2 = Real.sqrt b := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hb,Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hsq : |d|^2 ≤ (Real.sqrt (2*ρ)*a^(3/4:ℝ)*b^(1/4:ℝ))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) hρ),hA,hB]
    have h := mul_le_mul hjoint hmarg (abs_nonneg d) (by positivity : 0 ≤ ρ*Real.sqrt a*Real.sqrt b)
    linarith only [h,show (ρ*Real.sqrt a*Real.sqrt b)*(2*a) = 2*ρ*(a*Real.sqrt a)*Real.sqrt b by ring,
      show |d|^2 = |d| * |d| by ring]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem triangle_bound_four (A B : ℝ → ℝ) (p : ℝ) (hp : p ≤ 3)
    (hA : Measurable A) (hB : Measurable B) (hA₀ : ∀ x, 0 ≤ A x) (hB₀ : ∀ y, 0 ≤ B y)
    (hiA : IntegrableOn (fun x => x^(p-1)*A x) (Ioi (0:ℝ)))
    (hiB : IntegrableOn (fun y => y^(p-1)*B y) (Ioi (0:ℝ))) :
    let m := volume.restrict (Ioi (0:ℝ))
    let T (z : ℝ × ℝ) := if z.2 ≤ z.1 then
      |z.1|^(p-2)*(A z.1)^(3/4:ℝ)*(B z.2)^(1/4:ℝ) else 0
    Integrable T (m.prod m) ∧ (∫ z, T z ∂m.prod m) ≤
      4*(∫ x in Ioi (0:ℝ), x^(p-1)*A x)^(3/4:ℝ)*(∫ y in Ioi (0:ℝ), y^(p-1)*B y)^(1/4:ℝ) := by
  let ia := ∫ x in Ioi (0:ℝ), x^(p-1)*A x
  let ib := ∫ y in Ioi (0:ℝ), y^(p-1)*B y
  have ha : 0 ≤ ia := by
    apply setIntegral_nonneg measurableSet_Ioi
    exact fun x hx => mul_nonneg (Real.rpow_nonneg hx.le _) (hA₀ x)
  have hb : 0 ≤ ib := by
    apply setIntegral_nonneg measurableSet_Ioi
    exact fun x hx => mul_nonneg (Real.rpow_nonneg hx.le _) (hB₀ x)
  have ht := split_covariance_triangle_integrable p hp A B hA hB hA₀ hB₀ hiA hiB
  refine ⟨ht.1,ht.2.trans ?_⟩
  change (4*ia)^(3/4:ℝ)*((1/(13/4-p))*ib)^(1/4:ℝ) ≤ 4*ia^(3/4:ℝ)*ib^(1/4:ℝ)
  have hconst : 1/(13/4-p) ≤ 4 :=
    (div_le_iff₀ (by linarith : 0 < 13/4-p)).2 (by linarith)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg (div_nonneg zero_le_one (by linarith)) hb)
    (mul_le_mul_of_nonneg_right hconst hb) (by norm_num)) (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) ha,Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hb]
  calc
    _ = ((4:ℝ)^(3/4:ℝ)+(0:ℝ)) * (4:ℝ)^(1/4:ℝ) * ia^(3/4:ℝ)*ib^(1/4:ℝ) := by ring
    _ = _ := by rw [add_zero,← Real.rpow_add (by norm_num : 0 < (4:ℝ)),
        show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]

/-- Absolute covariance contribution on a quadrant after centering.
The proof uses both the mixed covariance and the two marginal bounds. -/
theorem split_covariance_power_quadrant (D : ℝ × ℝ → ℝ) (A B : ℝ → ℝ)
    (p ρ : ℝ) (hp₂ : 2 ≤ p) (hp₃ : p ≤ 3) (hρ : 0 ≤ ρ)
    (hD : Measurable D) (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ x, 0 ≤ A x) (hB₀ : ∀ y, 0 ≤ B y)
    (hiA : IntegrableOn (fun x => x^(p-1)*A x) (Ioi (0:ℝ)))
    (hiB : IntegrableOn (fun y => y^(p-1)*B y) (Ioi (0:ℝ)))
    (hjoint : ∀ z, 0 < z.1 → 0 < z.2 → |D z| ≤ ρ*Real.sqrt (A z.1)*Real.sqrt (B z.2))
    (hmarg : ∀ z, 0 < z.1 → 0 < z.2 → |D z| ≤ 2*A z.1 ∧ |D z| ≤ 2*B z.2) :
    let m := volume.restrict (Ioi (0:ℝ))
    let ia := ∫ x in Ioi (0:ℝ), x^(p-1)*A x
    let ib := ∫ y in Ioi (0:ℝ), y^(p-1)*B y
    (∫ z : ℝ × ℝ, |z.1+z.2|^(p-2)*|D z| ∂m.prod m) ≤
      8*Real.sqrt (2*ρ)*(ia^(3/4:ℝ)*ib^(1/4:ℝ)+ib^(3/4:ℝ)*ia^(1/4:ℝ)) := by
  let m := volume.restrict (Ioi (0:ℝ))
  let ia := ∫ x in Ioi (0:ℝ), x^(p-1)*A x
  let ib := ∫ y in Ioi (0:ℝ), y^(p-1)*B y
  let F (z : ℝ × ℝ) := if z.2 ≤ z.1 then
    |z.1|^(p-2)*(A z.1)^(3/4:ℝ)*(B z.2)^(1/4:ℝ) else 0
  let G (z : ℝ × ℝ) := if z.2 ≤ z.1 then
    |z.1|^(p-2)*(B z.1)^(3/4:ℝ)*(A z.2)^(1/4:ℝ) else 0
  let H (z : ℝ × ℝ) := |z.1+z.2|^(p-2)*|D z|
  let C := 2*Real.sqrt (2*ρ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF := triangle_bound_four A B p hp₃ hA hB hA₀ hB₀ hiA hiB
  have hG := triangle_bound_four B A p hp₃ hB hA hB₀ hA₀ hiB hiA
  have hGb : Integrable (fun z => G z.swap) (m.prod m) := hG.1.swap
  have him : Integrable (fun z => C*(F z+G z.swap)) (m.prod m) := (hF.1.add hGb).const_mul C
  have hmajor : ∀ᵐ z ∂m.prod m, H z ≤ C*(F z+G z.swap) := by
    have hx : ∀ᵐ z : ℝ × ℝ ∂m.prod m, 0 < z.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => Filter.Eventually.of_forall fun _ => hx)
    have hy : ∀ᵐ z : ℝ × ℝ ∂m.prod m, 0 < z.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
        (Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hx,hy] with z hx hy
    have hp₀ : 0 ≤ p-2 := by linarith
    have h2 : (2:ℝ)^(p-2) ≤ 2 := by
      calc
        _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := Real.rpow_one _
    have hpow (r : ℝ) (hr : 0 ≤ r) (h : |z.1+z.2| ≤ 2*r) :
        |z.1+z.2|^(p-2) ≤ 2*r^(p-2) := by
      refine (Real.rpow_le_rpow (abs_nonneg _) h hp₀).trans ?_
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr]
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr _)
    by_cases hle : z.2 ≤ z.1
    · have hr := split_covariance_interpolate (A z.1) (B z.2) (D z) ρ (hA₀ _) (hB₀ _) hρ
        (hjoint z hx hy) (hmarg z hx hy).1
      have hpow := hpow |z.1| (abs_nonneg _) (by
        rw [abs_of_pos (add_pos hx hy),abs_of_pos hx]
        linarith only [hle])
      refine (mul_le_mul hpow hr (abs_nonneg _) (by positivity)).trans ?_
      have hFz : F z = |z.1|^(p-2)*(A z.1)^(3/4:ℝ)*(B z.2)^(1/4:ℝ) := by simp [F,hle]
      have hGz : 0 ≤ G z.swap := by
        unfold G
        split
        · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hB₀ _) _))
            (Real.rpow_nonneg (hA₀ _) _)
        · exact le_rfl
      rw [hFz]
      dsimp only [C] at hC ⊢
      nlinarith only [mul_nonneg hC hGz]
    · have hr := split_covariance_interpolate (B z.2) (A z.1) (D z) ρ (hB₀ _) (hA₀ _) hρ
        (by simpa only [mul_right_comm (ρ) (Real.sqrt (A z.1))] using hjoint z hx hy)
        (hmarg z hx hy).2
      have hpow := hpow |z.2| (abs_nonneg _) (by
        rw [abs_of_pos (add_pos hx hy),abs_of_pos hy]
        linarith only [lt_of_not_ge hle])
      refine (mul_le_mul hpow hr (abs_nonneg _) (by positivity)).trans ?_
      have hGz : G z.swap = |z.2|^(p-2)*(B z.2)^(3/4:ℝ)*(A z.1)^(1/4:ℝ) := by
        simp [G,le_of_lt (lt_of_not_ge hle)]
      have hFz : F z = 0 := by simp [F,hle]
      rw [hFz,hGz]
      dsimp only [C]
      ring_nf
      exact le_rfl
  have hH : Integrable H (m.prod m) := by
    have hmeas : Measurable H := by unfold H; fun_prop
    refine him.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hmajor] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))]
    exact hx
  have heq : (∫ z, C*(F z+G z.swap) ∂m.prod m) = C*((∫ z, F z ∂m.prod m)+(∫ z, G z ∂m.prod m)) := by
    rw [integral_const_mul,integral_add hF.1 hGb,integral_prod_swap G]
  refine (integral_mono_ae hH him hmajor).trans ?_
  rw [heq]
  change C*((∫ z, F z ∂m.prod m)+(∫ z, G z ∂m.prod m)) ≤
    8*Real.sqrt (2*ρ)*(ia^(3/4:ℝ)*ib^(1/4:ℝ)+ib^(3/4:ℝ)*ia^(1/4:ℝ))
  exact (mul_le_mul_of_nonneg_left (add_le_add hF.2 hG.2) hC).trans_eq (by dsimp only [C,ia,ib]; ring)

end
end WindowMerge

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Joined.LastTools.PosPart

@[expose] public section

namespace Location

open Filter LastTools MeasureTheory Set
open scoped Topology

noncomputable section

def kernel (x t : ℝ) : ℝ := Real.exp (x*t-t^2/2)

private theorem kernel_deriv (x t : ℝ) :
    HasDerivAt (kernel x) ((x-t)*kernel x t) t := by
  unfold kernel
  apply HasDerivAt.congr_deriv ((((hasDerivAt_id t).const_mul x).sub
    ((hasDerivAt_pow 2 t).div_const 2)).exp)
  dsimp [id]
  ring

private theorem gaussian_power_integrable (n : ℕ) :
    IntegrableOn (fun t : ℝ => t^n*kernel 0 t) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num)
    (show (-1:ℝ)<(n:ℝ) by exact neg_one_lt_zero.trans_le (Nat.cast_nonneg n))
  convert h using 1
  ext t
  rw [Real.rpow_natCast]
  simp only [kernel, zero_mul, zero_sub]
  congr 1
  congr 1
  ring

private theorem kernel_power_integrable (x : ℝ) (hx : x ≤ 0) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t^n*kernel x t) (Ioi 0) := by
  apply (gaussian_power_integrable n).mono'
  · unfold kernel
    exact (by fun_prop : Continuous (fun t : ℝ => t ^ n * Real.exp (x*t-t^2/2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := ht.out.le
    rw [Real.norm_of_nonneg (by unfold kernel; positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      simp only [zero_mul]
      linarith only [mul_nonpos_of_nonpos_of_nonneg hx ht₀])) (by positivity)

private theorem kernel_power_tendsto (x : ℝ) (hx : x ≤ 0) (n : ℕ) :
    Tendsto (fun t : ℝ => t^n*kernel x t) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1/2) (by norm_num)
  simp only [Real.rpow_natCast] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold kernel
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht₀ : 0 ≤ t := by linarith
    unfold kernel
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hx ht₀, mul_nonneg ht₀ (sub_nonneg.mpr ht)]

private theorem ratio_kernel (x : ℝ) : ratio x = ∫ t in Ioi 0, kernel x t := by
  let g := fun t : ℝ => (1-Phi (t-x))/phi x
  have hphi : ∀ t : ℝ, phi (t-x)/phi x = kernel x t := by
    intro t
    unfold phi kernel
    have hc := Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)
    rw [div_div_div_cancel_right₀ hc.ne', ← Real.exp_sub]
    congr 1
    ring
  have hd : ∀ t ∈ Ici 0, HasDerivAt g (-kernel x t) t := by
    intro t _
    have h := ((hasDerivAt_Phi (t-x)).comp t ((hasDerivAt_id t).sub_const x)).const_sub 1
    apply (h.div_const (phi x)).congr_deriv
    rw [mul_one, neg_div, hphi]
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h := tendsto_Phi.comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id)
    simpa only [g, Function.comp_def, sub_eq_add_neg, id_eq, add_neg_cancel, zero_div] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub h).div_const (phi x)
  have h := integral_Ioi_of_hasDerivAt_of_nonpos' hd
    (fun t _ => neg_nonpos.mpr (Real.exp_pos _).le) hlim
  rw [integral_neg, zero_sub, neg_inj] at h
  rw [h]
  simp only [g, zero_sub, Phi_neg, sub_sub_cancel, ratio]

private theorem dd_kernel (x : ℝ) (hx : x ≤ 0) : dd x = ∫ t in Ioi 0, t*kernel x t := by
  have hd : ∀ t ∈ Ici 0, HasDerivAt (kernel x) (x*kernel x t-t*kernel x t) t := by
    intro t _
    exact (kernel_deriv x t).congr_deriv (by ring)
  have h₀ : IntegrableOn (kernel x) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using kernel_power_integrable x hx 0
  have h₁ : IntegrableOn (fun t => t*kernel x t) (Ioi 0) := by
    simpa only [pow_one] using kernel_power_integrable x hx 1
  have hlim : Tendsto (kernel x) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using kernel_power_tendsto x hx 0
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((h₀.const_mul x).sub h₁) hlim
  rw [integral_sub (h₀.const_mul x) h₁, integral_const_mul, ← ratio_kernel] at h
  have hK : kernel x 0 = 1 := by simp [kernel]
  rw [hK, zero_sub] at h
  unfold dd
  linarith only [h]

/-- The derivative of `dd` is the second moment of a Gaussian kernel
tilted on the negative half-line. -/
theorem dd_derivative_kernel (x : ℝ) (hx : x ≤ 0) :
    ratio x + x * dd x = ∫ t in Ioi 0, t^2*kernel x t := by
  have hd : ∀ t ∈ Ici 0, HasDerivAt (fun u => u*kernel x u)
      (kernel x t + x*(t*kernel x t)-t^2*kernel x t) t := by
    intro t _
    exact (((hasDerivAt_id t).mul (kernel_deriv x t)).congr_deriv (by dsimp [id]; ring))
  have h₀ : IntegrableOn (kernel x) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using kernel_power_integrable x hx 0
  have h₁ : IntegrableOn (fun t => t*kernel x t) (Ioi 0) := by
    simpa only [pow_one] using kernel_power_integrable x hx 1
  have h₂ := kernel_power_integrable x hx 2
  have hlim : Tendsto (fun t => t*kernel x t) atTop (𝓝 0) := by
    simpa only [pow_one] using kernel_power_tendsto x hx 1
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((h₀.add (h₁.const_mul x)).sub h₂) hlim
  change (∫ t in Ioi (0:ℝ), (kernel x + fun u => x*(u*kernel x u)) t - t^2*kernel x t) = _ at h
  rw [integral_sub (h₀.add (h₁.const_mul x)) h₂] at h
  change (∫ t in Ioi (0:ℝ), kernel x t + x*(t*kernel x t)) - _ = _ at h
  rw [integral_add h₀ (h₁.const_mul x),
    integral_const_mul, ← ratio_kernel, ← dd_kernel x hx, zero_mul, sub_zero] at h
  linarith only [h]


private theorem kernel_diff (x y t : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) (ht : 0 ≤ t) :
    |kernel x t - kernel y t| ≤ (t*kernel 0 t)*|x-y| := by
  have hd (z : ℝ) : HasDerivAt (fun u => kernel u t) (t*kernel z t) z := by
    simpa only [kernel, id_eq, one_mul, mul_comm t] using
      (((hasDerivAt_id z).mul_const t).sub_const (t^2/2)).exp
  have hbound (z : ℝ) (hz : z ∈ Iic (0:ℝ)) : ‖t*kernel z t‖ ≤ t*kernel 0 t := by
    rw [Real.norm_of_nonneg (mul_nonneg ht (show 0 ≤ kernel z t from (Real.exp_pos _).le))]
    apply mul_le_mul_of_nonneg_left _ ht
    unfold kernel
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonpos_of_nonpos_of_nonneg (show z ≤ 0 from hz) ht, zero_mul t]
  simpa only [Real.norm_eq_abs] using (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) hbound hy hx

/-- Lipschitz continuity of the second derivative on each smooth branch.
The constant is the unnormalized third absolute Gaussian moment on
the positive half-line. -/
theorem dd_derivative_lipschitz (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
    |(ratio x + x*dd x) - (ratio y + y*dd y)| ≤
      (∫ t in Ioi 0, t^3*kernel 0 t)*|x-y| := by
  rw [dd_derivative_kernel x hx, dd_derivative_kernel y hy,
    ← integral_sub (kernel_power_integrable x hx 2) (kernel_power_integrable y hy 2)]
  calc
    _ ≤ ∫ t in Ioi 0, ‖t^2*kernel x t-t^2*kernel y t‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Ioi (0:ℝ))) (fun t => t^2*kernel x t-t^2*kernel y t)
    _ ≤ ∫ t in Ioi 0, (t^3*kernel 0 t)*|x-y| := by
      apply setIntegral_mono_on
        ((kernel_power_integrable x hx 2).sub (kernel_power_integrable y hy 2)).norm
        ((gaussian_power_integrable 3).mul_const _) measurableSet_Ioi
      intro t ht
      rw [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)]
      refine (mul_le_mul_of_nonneg_left (kernel_diff x y t hx hy ht.out.le) (sq_nonneg t)).trans_eq ?_
      ring
    _ = _ := integral_mul_const _ _

/-- The value at zero is chosen to make the second derivative an odd
test function. It is used as a derivative only off zero. -/
def posSteinSecond (x : ℝ) : ℝ :=
  if x < 0 then -(phi 0*(ratio x + x*dd x))
  else if x = 0 then 0 else phi 0*(ratio (-x) + (-x)*dd (-x))

theorem posSteinSecond_odd (x : ℝ) : posSteinSecond (-x) = -posSteinSecond x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hn : 0 < -x := neg_pos.mpr h
    simp [posSteinSecond, h, hn.not_gt, hn.ne', neg_neg]
  · simp [posSteinSecond]
  · have hn : -x < 0 := neg_neg_of_pos h
    simp [posSteinSecond, h.not_gt, h.ne', hn]

theorem posSteinSecond_bound (x : ℝ) : |posSteinSecond x| ≤ 1/2 := by
  unfold posSteinSecond
  split_ifs with hx hz
  · rw [abs_neg, abs_mul, abs_of_pos (phi_pos 0)]
    exact (mul_le_mul_of_nonneg_left (dd_deriv_le hx.le) (phi_pos 0).le).trans_eq phi_mul_ratio
  · norm_num
  · rw [abs_mul, abs_of_pos (phi_pos 0)]
    exact (mul_le_mul_of_nonneg_left (dd_deriv_le (neg_nonpos.mpr (le_of_not_gt hx)))
      (phi_pos 0).le).trans_eq phi_mul_ratio

theorem hasDerivAt_posS'_off_zero (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt posS' (posSteinSecond x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hd := ((hasDerivAt_dd x).const_mul (phi 0)).neg
    convert hd.congr_of_eventuallyEq (f₁ := posS') (by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [posS', abs_of_neg (show y < 0 from hy), neg_neg]) using 1
    simp [posSteinSecond, h]
  · have hd := (((hasDerivAt_dd (-x)).comp x (hasDerivAt_neg x)).const_mul (phi 0)).neg
    refine (hd.congr_of_eventuallyEq (f₁ := posS') (by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [posS', abs_of_pos (show 0 < y from hy)])).congr_deriv ?_
    simp only [posSteinSecond, h.not_gt, hx, ite_false]
    ring


/-- The smooth-branch Lipschitz constant of the positive-part Stein solution. -/
def steinCurvature : ℝ := phi 0 * ∫ t in Ioi 0, t^3 * kernel 0 t

theorem steinCurvature_nonneg : 0 ≤ steinCurvature := by
  unfold steinCurvature
  apply mul_nonneg (phi_pos 0).le
  exact setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht₀ : 0 ≤ t := ht.out.le
    unfold kernel
    positivity

theorem posSteinSecond_branch_lip (x y : ℝ) (hxy : (x < 0 ∧ y < 0) ∨ (0 < x ∧ 0 < y)) :
    |posSteinSecond x-posSteinSecond y| ≤ steinCurvature * |x-y| := by
  rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h := mul_le_mul_of_nonneg_left (dd_derivative_lipschitz x y hx.le hy.le) (phi_pos 0).le
    simp only [posSteinSecond, hx, hy, ite_true]
    rw [neg_sub_neg, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (phi_pos 0), steinCurvature, mul_assoc]
    exact h
  · have h := mul_le_mul_of_nonneg_left (dd_derivative_lipschitz (-x) (-y)
      (neg_nonpos.mpr hx.le) (neg_nonpos.mpr hy.le)) (phi_pos 0).le
    rw [neg_sub_neg, abs_sub_comm y x] at h
    simp only [posSteinSecond, hx.not_gt, hy.not_gt, hx.ne', hy.ne', ite_false]
    rw [← mul_sub, abs_mul, abs_of_pos (phi_pos 0), steinCurvature, mul_assoc]
    exact h

/-- Quadratic error for the derivative on one open half-line. -/
theorem posS'_branch_remainder (a b : ℝ) (hab : a ≤ b)
    (hsign : b < 0 ∨ 0 < a) :
    |posS' b - posS' a - (b-a)*posSteinSecond a| ≤ steinCurvature*(b-a)^2 := by
  let f := fun x : ℝ => posS' x - posS' a - (x-a)*posSteinSecond a
  have hder (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt f (posSteinSecond x-posSteinSecond a) x := by
    have hn : x ≠ 0 := by rcases hsign with h | h <;> linarith only [hx.1,hx.2,h]
    exact (((hasDerivAt_posS'_off_zero x hn).sub_const (posS' a)).sub
      (((hasDerivAt_id x).sub_const a).mul_const (posSteinSecond a))).congr_deriv (by simp)
  have hbound (x : ℝ) (hx : x ∈ Icc a b) :
      ‖posSteinSecond x-posSteinSecond a‖ ≤ steinCurvature*(b-a) := by
    rw [Real.norm_eq_abs]
    refine (posSteinSecond_branch_lip x a ?_).trans ?_
    · rcases hsign with h | h
      · exact Or.inl ⟨hx.2.trans_lt h,hab.trans_lt h⟩
      · exact Or.inr ⟨h.trans_le hx.1,h⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) steinCurvature_nonneg
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbound ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
  simpa only [Real.norm_eq_abs, f, sub_self, zero_mul, abs_of_nonneg (sub_nonneg.mpr hab),
    mul_assoc, pow_two, sub_zero] using h

/-- Trapezoid error on a smooth branch, where the line segment stays on
one side of the singularity. -/
theorem posS_branch_trapezoid (a b : ℝ) (hab : a ≤ b)
    (hsign : b < 0 ∨ 0 < a) :
    |posS b - posS a - (b-a)*(posS' a+posS' b)/2| ≤
      (3/2)*steinCurvature*(b-a)^3 := by
  let f := fun x : ℝ => posS x - posS a - (x-a)*posS' a - (x-a)^2/2*posSteinSecond a
  have hder (x : ℝ) :
      HasDerivAt f (posS' x - posS' a - (x-a)*posSteinSecond a) x := by
    have h := ((hasDerivAt_posS x).sub_const (posS a)).sub
      (((hasDerivAt_id x).sub_const a).mul_const (posS' a))
    have hq := ((((hasDerivAt_id x).sub_const a).pow 2).div_const 2).mul_const (posSteinSecond a)
    exact (h.sub hq).congr_deriv (by norm_num)
  have hbound (x : ℝ) (hx : x ∈ Icc a b) :
      ‖posS' x - posS' a - (x-a)*posSteinSecond a‖ ≤ steinCurvature*(b-a)^2 := by
    rw [Real.norm_eq_abs]
    refine (posS'_branch_remainder a x hx.1 (hsign.imp (fun h => hx.2.trans_lt h) id)).trans ?_
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab)).2
      (sub_le_sub_right hx.2 _)) steinCurvature_nonneg
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hder x).hasDerivWithinAt) hbound ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
  have hf : f a = 0 := by simp [f]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hf, sub_zero, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have hr := posS'_branch_remainder a b hab hsign
  have hE : posS b - posS a - (b-a)*(posS' a+posS' b)/2 =
      f b - ((b-a)/2)*(posS' b-posS' a-(b-a)*posSteinSecond a) := by unfold f; ring
  rw [hE]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by norm_num))]
  have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ (b-a)/2 by positivity)
  calc
    _ ≤ steinCurvature*(b-a)^2*(b-a) + (b-a)/2*(steinCurvature*(b-a)^2) :=
      add_le_add h hmul
    _ = _ := by ring


private theorem same_branch_of_abs_gap (a b : ℝ) (hab : |b-a| < |a|) :
    (a < 0 ∧ b < 0) ∨ (0 < a ∧ 0 < b) := by
  have h := abs_lt.mp hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [abs_of_neg ha] at h
    exact Or.inl ⟨ha, by linarith only [h.2]⟩
  · rw [abs_zero] at hab
    exact ((abs_nonneg (b-0)).not_gt hab).elim
  · rw [abs_of_pos ha] at h
    exact Or.inr ⟨ha, by linarith only [h.1]⟩

/-- The only linear remainder of the first derivative occurs when the
exchange can cross zero. -/
theorem posS'_remainder (a b : ℝ) :
    |posS' b-posS' a-(b-a)*posSteinSecond a| ≤
      2*steinCurvature*|b-a|^2 + |b-a| *(if |a| ≤ |b-a| then 1 else 0) := by
  by_cases h : |a| ≤ |b-a|
  · rw [ite_eq_left h, mul_one]
    have hE := abs_sub (posS' b-posS' a) ((b-a)*posSteinSecond a)
    rw [abs_mul] at hE
    have hLip := posS'_lip b a
    have hbound := mul_le_mul_of_nonneg_left (posSteinSecond_bound a) (abs_nonneg (b-a))
    have hn : 0 ≤ 2*steinCurvature*|b-a|^2 := by have := steinCurvature_nonneg; positivity
    linarith only [hE,hLip,hbound,hn]
  · rw [ite_eq_right h, mul_zero, add_zero]
    have hs := same_branch_of_abs_gap a b (lt_of_not_ge h)
    rcases le_total a b with hab | hba
    · rw [sq_abs]
      have hn := mul_nonneg steinCurvature_nonneg (sq_nonneg (b-a))
      have hR := posS'_branch_remainder a b hab (hs.imp And.right And.left)
      linarith only [hR,hn]
    · have hR := posS'_branch_remainder b a hba
        (hs.imp And.left And.right)
      have hL := posSteinSecond_branch_lip a b hs
      have hEq : posS' b-posS' a-(b-a)*posSteinSecond a =
          -(posS' a-posS' b-(a-b)*posSteinSecond b) +
            (a-b)*(posSteinSecond a-posSteinSecond b) := by ring
      rw [hEq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_sub_comm b a]
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hL ⊢
      have hmul := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hba)
      nlinarith only [hR,hmul]

/-- The trapezoid residual has cubic order on either smooth branch
and quadratic order on exchanges which may cross zero. -/
theorem posS_trapezoid_remainder (a b : ℝ) :
    |posS b-posS a-(b-a)*(posS' a+posS' b)/2| ≤
      (3/2)*steinCurvature*|b-a|^3 + |b-a|^2*(if |a| ≤ |b-a| then 1 else 0) := by
  by_cases h : |a| ≤ |b-a|
  · rw [ite_eq_left h, mul_one]
    have hT := taylor_lip hasDerivAt_posS (w := a) (c := 1/2)
      (fun u => posS'_lip u a) b
    have hE : posS b-posS a-(b-a)*(posS' a+posS' b)/2 =
        (posS b-posS a-(b-a)*posS' a)+(b-a)/2*(posS' a-posS' b) := by ring
    rw [hE]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hL := mul_le_mul_of_nonneg_left (posS'_lip a b) (by positivity : 0 ≤ |b-a|/2)
    rw [abs_sub_comm a b] at hL
    have hN : 0 ≤ (3/2)*steinCurvature*|b-a|^3 := by have := steinCurvature_nonneg; positivity
    nlinarith only [hT,hL,hN,sq_abs (b-a)]
  · rw [ite_eq_right h,mul_zero,add_zero]
    have hs := same_branch_of_abs_gap a b (lt_of_not_ge h)
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact posS_branch_trapezoid a b hab (hs.imp And.right And.left)
    · have e : posS b-posS a-(b-a)*(posS' a+posS' b)/2 =
          -(posS a-posS b-(a-b)*(posS' b+posS' a)/2) := by ring
      rw [e, abs_neg, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact posS_branch_trapezoid b a hba (hs.imp And.left And.right)

theorem posSteinSecond_positive (x : ℝ) (hx : 0 < x) :
    0 ≤ posSteinSecond x := by
  simp only [posSteinSecond,hx.not_gt,hx.ne',ite_false]
  rw [dd_derivative_kernel (-x) (neg_nonpos.mpr hx.le)]
  apply mul_nonneg (phi_pos 0).le
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => by
    apply mul_nonneg (sq_nonneg _)
    exact (Real.exp_pos _).le

theorem posSteinSecond_antitone (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    posSteinSecond y ≤ posSteinSecond x := by
  have hy := hx.trans_le hxy
  simp only [posSteinSecond,hx.not_gt,hy.not_gt,hx.ne',hy.ne',ite_false]
  rw [dd_derivative_kernel (-x) (neg_nonpos.mpr hx.le),
    dd_derivative_kernel (-y) (neg_nonpos.mpr hy.le)]
  apply mul_le_mul_of_nonneg_left _ (phi_pos 0).le
  refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
  · exact kernel_power_integrable (-y) (neg_nonpos.mpr hy.le) 2
  · exact kernel_power_integrable (-x) (neg_nonpos.mpr hx.le) 2
  · intro t ht
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right (neg_le_neg hxy) (Set.mem_Ioi.mp ht).le]

end
end Location

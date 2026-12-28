module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Joined.SparseLattice

@[expose] public section

/-! Uniform Gaussian tail contraction for quantile inversion (§3.1). -/

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace Diffuse

def splitGaussianTail (a : ℝ) : ℝ := ∫ x in Ioi a, splitGaussianKernel x

private theorem splitGaussian_continuous : Continuous splitGaussianKernel := by
  unfold splitGaussianKernel
  fun_prop

private theorem splitGaussian_integrable : Integrable splitGaussianKernel := by
  convert (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) using 1
  ext x
  unfold splitGaussianKernel
  congr 1
  ring

private theorem splitGaussian_deriv (a : ℝ) :
    HasDerivAt splitGaussianKernel (-(a * splitGaussianKernel a)) a := by
  have h := ((hasDerivAt_pow 2 a).div_const 2).neg.exp
  convert h using 1
  · rfl
  · simp only [splitGaussianKernel, Nat.cast_ofNat, Pi.neg_apply]
    ring

private theorem splitGaussian_neg_tendsto :
    Tendsto (fun x => -splitGaussianKernel x) atTop (𝓝 0) := by
  have hpow := (tendsto_pow_atTop (by norm_num : 2 ≠ 0) :
    Tendsto (fun x : ℝ => x ^ 2) atTop atTop)
  have ht := hpow.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  simpa [splitGaussianKernel, Function.comp_def] using h.neg

private theorem splitGaussian_first (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in Ioi a, x * splitGaussianKernel x) = splitGaussianKernel a := by
  simpa only [zero_sub, neg_neg] using (integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x => -splitGaussianKernel x) (g' := fun x => x * splitGaussianKernel x) (a := a)
    (fun x _ => by simpa only [Pi.neg_def, neg_neg] using (splitGaussian_deriv x).neg)
    (fun x hx => mul_nonneg (ha.trans (show a < x from hx).le) (Real.exp_nonneg _)) splitGaussian_neg_tendsto)

private theorem splitGaussian_moment_integrable (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun x => x * splitGaussianKernel x) (Ioi a) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => by simpa only [Pi.neg_def, neg_neg] using (splitGaussian_deriv x).neg)
    (fun x hx => mul_nonneg (ha.trans (show a < x from hx).le) (Real.exp_nonneg _)) splitGaussian_neg_tendsto

private theorem splitGaussian_tail_hasDeriv (a : ℝ) :
    HasDerivAt splitGaussianTail (-splitGaussianKernel a) a := by
  have hf := splitGaussian_continuous
  have hi := splitGaussian_integrable
  have heq (x : ℝ) : splitGaussianTail x =
      splitGaussianTail 0 - ∫ y in (0 : ℝ)..x, splitGaussianKernel y := by
    dsimp [splitGaussianTail]
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn]
    ring
  have h := (hasDerivAt_const a (splitGaussianTail 0)).sub
    (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable (a := 0) (b := a))
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt)
  convert h using 1
  · funext x
    exact heq x
  · ring

private theorem gaussianTail_hazard_bound (a : ℝ) (ha : 0 ≤ a) :
    (1 + a) * splitGaussianTail a ≤ 3 * splitGaussianKernel a := by
  have hi := splitGaussian_integrable
  have hx (x : ℝ) (hx : a ≤ x) : splitGaussianKernel x ≤ splitGaussianKernel a := by
    unfold splitGaussianKernel
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x+a)]
  have hlin (b c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) :
      c * splitGaussianTail b ≤ splitGaussianKernel b := by
    rw [splitGaussianTail, ← integral_const_mul, ← splitGaussian_first b (hc.trans hcb)]
    exact setIntegral_mono_on (hi.integrableOn.const_mul c)
      (splitGaussian_moment_integrable b (hc.trans hcb)) measurableSet_Ioi
      (fun x hx => mul_le_mul_of_nonneg_right (hcb.trans hx.le) (Real.exp_nonneg _))
  have hnear : (∫ x in Ioc a (a+1), splitGaussianKernel x) ≤ splitGaussianKernel a := by
    calc
      _ ≤ ∫ _x in Ioc a (a+1), splitGaussianKernel a :=
        setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_Ioc_lt_top.ne))
          measurableSet_Ioc (fun x hx' => hx x hx'.1.le)
      _ = _ := by simp [measureReal_def, Real.volume_Ioc]
  have hsum : splitGaussianTail a =
      (∫ x in Ioc a (a+1), splitGaussianKernel x) + splitGaussianTail (a+1) := by
    have heq := intervalIntegral.integral_Ioi_sub_Ioi hi.integrableOn (show a ≤ a + 1 by linarith)
    rw [intervalIntegral.integral_of_le (show a ≤ a + 1 by linarith)] at heq
    unfold splitGaussianTail
    linarith
  have hfar := hlin (a+1) 1 (by norm_num) (by linarith)
  have hd := hlin a a ha le_rfl
  linarith [hx (a+1) (by linarith)]

/-- The Gaussian upper tail decreases by at least an exponential in the
shift times one plus the starting standardized coordinate. -/
theorem splitGaussian_tail_contract (a κ : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) :
    splitGaussianTail (a + κ) ≤ splitGaussianTail a * Real.exp (-(1+a)*κ/3) := by
  let c := (1+a)/3
  let F := fun x => Real.exp (c * (x-a)) * splitGaussianTail x
  have hF (x : ℝ) : HasDerivAt F
      (Real.exp (c * (x-a)) * (c * splitGaussianTail x - splitGaussianKernel x)) x := by
    have hd := ((hasDerivAt_id x).sub_const a).const_mul c
    convert hd.exp.mul (splitGaussian_tail_hasDeriv x) using 1
    · rfl
    · dsimp [id]
      ring
  have hmono : AntitoneOn F (Ici a) := antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun x _ => (hF x).continuousAt.continuousWithinAt)
    (fun x _ => (hF x).differentiableAt.differentiableWithinAt) (fun x hx => by
      have hax : a ≤ x := interior_subset hx
      have hx₀ := ha.trans hax
      have ht : 0 ≤ splitGaussianTail x := integral_nonneg (fun _ => Real.exp_nonneg _)
      rw [(hF x).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      have h := mul_le_mul_of_nonneg_right (show 1+a ≤ 1+x by linarith) ht
      dsimp [c]
      nlinarith [gaussianTail_hazard_bound x hx₀])
  have h := hmono (self_mem_Ici : a ∈ Ici a)
    (show a + κ ∈ Ici a from le_add_of_nonneg_right hκ) (le_add_of_nonneg_right hκ)
  dsimp [F] at h
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, add_sub_cancel_left] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-(c*κ)))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
  have he : -(c * κ) = -(1 + a) * κ / 3 := by dsimp [c]; ring
  rw [mul_comm (Real.exp _) (splitGaussianTail a), he] at hm
  exact hm

/-- A fixed lower bound for the Gaussian hazard persists across zero. -/
theorem splitGaussian_tail_contract_signed :
    ∃ c : ℝ, 0 < c ∧ ∀ (a t : ℝ), -1 ≤ a → 0 ≤ t →
      splitGaussianTail (a+t) ≤ splitGaussianTail a * Real.exp (-(c*(1+max a 0)*t)) := by
  let c := min (1/3 : ℝ) (Real.exp (-(1/2 : ℝ)) / Real.sqrt (2*Real.pi))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c,hc,?_⟩
  intro a t ha ht
  let d := c*(1+max a 0)
  let F := fun x => Real.exp (d*(x-a))*splitGaussianTail x
  have hF (x : ℝ) : HasDerivAt F (Real.exp (d*(x-a))*(d*splitGaussianTail x-splitGaussianKernel x)) x := by
    have h := ((hasDerivAt_id x).sub_const a).const_mul d
    convert h.exp.mul (splitGaussian_tail_hasDeriv x) using 1
    · rfl
    · dsimp [id]
      ring
  have hbound (x : ℝ) (hx : a ≤ x) : d*splitGaussianTail x ≤ splitGaussianKernel x := by
    have hx' : 0 ≤ splitGaussianTail x := integral_nonneg (fun _ => Real.exp_nonneg _)
    rcases le_total 0 x with hx₀|hx₀
    · have hc' : c ≤ (1 : ℝ)/3 := min_le_left _ _
      have hmx : max a 0 ≤ x := max_le hx hx₀
      have hcx : d ≤ (1+x)/3 := by
        calc
          d ≤ (1/3)*(1+x) :=
            mul_le_mul hc' (add_le_add le_rfl hmx) (by positivity) (by norm_num)
          _ = _ := by ring
      have h := mul_le_mul_of_nonneg_right hcx hx'
      have h₁ := gaussianTail_hazard_bound x hx₀
      exact h.trans (by linarith only [h₁, show (1+x)/3*splitGaussianTail x =
        ((1+x)*splitGaussianTail x)/3 by ring])
    · have hmax : max a 0 = 0 := max_eq_right (hx.trans hx₀)
      have hi : splitGaussianTail x ≤ Real.sqrt (2*Real.pi) := by
        refine (setIntegral_le_integral splitGaussian_integrable
          (ae_of_all _ fun _ => Real.exp_nonneg _)).trans_eq ?_
        have he (y : ℝ) : splitGaussianKernel y = Real.exp (-(1/2 : ℝ)*y^2) := by
          unfold splitGaussianKernel
          congr 1
          ring
        simp_rw [he, integral_gaussian]
        congr 1
        ring
      have hk : Real.exp (-(1/2 : ℝ)) ≤ splitGaussianKernel x := by
        unfold splitGaussianKernel
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) (show 0 ≤ 1-x by linarith)]
      dsimp [d]
      rw [hmax,add_zero,mul_one]
      have hm : c ≤ Real.exp (-(1/2 : ℝ))/Real.sqrt (2*Real.pi) := min_le_right _ _
      refine (mul_le_mul hm hi hx' (by positivity)).trans ?_
      rw [div_mul_cancel₀ _ (by positivity)]
      exact hk
  have hmono : AntitoneOn F (Ici a) := antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun x _ => (hF x).continuousAt.continuousWithinAt)
    (fun x _ => (hF x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hF x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (sub_nonpos.mpr (hbound x (interior_subset hx))))
  have h := hmono (self_mem_Ici : a ∈ Ici a)
    (show a+t ∈ Ici a from le_add_of_nonneg_right ht) (le_add_of_nonneg_right ht)
  dsimp [F] at h
  rw [sub_self,mul_zero,Real.exp_zero,one_mul,add_sub_cancel_left] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-(d*t)))
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,mul_comm] at hm
  exact hm

end Diffuse

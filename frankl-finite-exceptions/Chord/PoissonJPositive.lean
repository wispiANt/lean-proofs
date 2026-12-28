module

public import Chord.PoissonTiltJIntegrable
public import Chord.PoissonQuantile
public import Chord.TiltJMonotone

@[expose] public section

/-! The positive Poisson tilt integral increases with variance and has
an exact expression at the unit-jump benchmark. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

theorem poissonJ_positive_mono_variance {δ v V : ℝ}
    (hδ : 0 < δ) (hv : 0 < v) (hV : v ≤ V) :
    (∫ s in Ioi 0, poissonJIntegrand δ v s) ≤ ∫ s in Ioi 0, poissonJIntegrand δ V s := by
  let g : ℝ → ℝ := (fun t => Real.exp t-1)-id
  let N (u t : ℝ) := 1-Real.exp (-u*g t)
  let D (u t : ℝ) := u*(Real.exp t-1)*Real.exp (-u*g t)
  let W := poissonJIntegrand δ
  have hN (u t : ℝ) : HasDerivAt (N u) (D u t) t := by
    have hg : HasDerivAt g (Real.exp t-1) t := by
      simpa only [g,id_eq,mul_one] using
        (((hasDerivAt_id t).exp.sub_const 1).sub (hasDerivAt_id t))
    have he := ((hg.const_mul (-u)).exp).const_sub 1
    have hprod : -(Real.exp (-u*g t)*(-u*(Real.exp t-1))) = D u t := by
      unfold D
      ring
    rwa [hprod] at he
  have hc (u : ℝ) : Continuous (D u) := by dsimp [D,g]; fun_prop
  have hW (u : ℝ) : Continuous (W u) := continuous_poissonJIntegrand δ u
  have hN₀ (u : ℝ) : N u 0 = 0 := by simp [N,g,Pi.sub_apply]
  have hD₀ (u : ℝ) : D u 0 = 0 := by simp [D]
  have hEq (u t : ℝ) (ht : 0 < t) : W u t = tiltWeight (1-δ) t*D u t := by
    have h := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    unfold W poissonJIntegrand tiltWeight D g
    simp only [Pi.sub_apply,id_eq]
    rw [show (1-δ)*t-u*(Real.exp t-1-t) = (1-δ)*t+(-u*(Real.exp t-1-t)) by ring,Real.exp_add]
    field_simp [h]
  have hle (t : ℝ) (_ : 0 ≤ t) : N v t ≤ N V t := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    have hg : 0 ≤ g t := by change 0 ≤ Real.exp t-1-t; linarith only [Real.add_one_le_exp t]
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hV hg)
  have hlim (u : ℝ) (hu : 0 < u) :
      Tendsto (fun t => ∫ s in 0..t, W u s) atTop (𝓝 (∫ s in Ioi 0, W u s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_poissonJIntegrand_pos hδ hu) tendsto_id
  apply le_of_tendsto_of_tendsto (hlim v hv) (hlim V (hv.trans_le hV))
  exact eventually_atTop.mpr ⟨1,fun t ht => weighted_integral_derivative_le_from_zero
    (show 1-δ ≤ 1 by linarith) (zero_lt_one.trans_le ht) (hN v) (hN V) (hc v) (hc V)
    ((hN₀ v).trans (hN₀ V).symm) ((hD₀ v).trans (hD₀ V).symm)
    hle (hW v) (hW V) (hEq v) (hEq V)⟩

noncomputable def poissonSlope (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x)*x^k/k.factorial

theorem poissonSlope_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < poissonSlope k x :=
  div_pos (mul_pos (Real.exp_pos _) (pow_pos hx _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem poissonJ_positive_eq_benchmark (k : ℕ) {x : ℝ} (hx : (k : ℝ) < x) :
    (∫ s in Ioi 0, poissonJIntegrand (x-k) x s) = poisCDF k x/poissonSlope k x := by
  let L := poissonSlope k x
  let δ := x-(k : ℝ)
  let F (s : ℝ) := -(poisCDF k (x*Real.exp s))/L
  have hx₀ := (Nat.cast_nonneg (α := ℝ) k).trans_lt hx
  have hL := poissonSlope_pos k hx₀
  have hD (s : ℝ) : HasDerivAt F (poissonJIntegrand δ x s) s := by
    have h := (((poisCDF_hasDerivAt k (x*Real.exp s)).comp s
      ((hasDerivAt_id s).exp.const_mul x)).neg).div_const L
    have h' : HasDerivAt F
        ((Real.exp (-(x*Real.exp s))*(x*Real.exp s)^k/k.factorial)*(x*Real.exp s)/L) s := by
      simpa only [F,Function.comp_apply,Pi.neg_apply,id_eq,mul_one,neg_mul,neg_neg] using h
    convert h' using 1
    unfold poissonJIntegrand L poissonSlope δ
    rw [show (1-(x-(k : ℝ)))*s-x*(Real.exp s-1-s) =
      (k : ℝ)*s+s+(- (x*Real.exp s))+x by ring]
    rw [mul_pow,← Real.exp_nat_mul]
    simp only [Real.exp_add,Real.exp_neg]
    field_simp [pow_ne_zero _ hx₀.ne', (Real.exp_pos x).ne']
  have hInt := integrableOn_poissonJIntegrand_pos (sub_pos.mpr hx) hx₀
  have hlim : Tendsto (fun s => ∫ t in 0..s, poissonJIntegrand δ x t) atTop
      (𝓝 (∫ s in Ioi 0, poissonJIntegrand δ x s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id
  have hF : Tendsto F atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atTop.const_mul_atTop hx₀
    simpa only [F,neg_zero,zero_div,Function.comp_apply] using ((tendsto_poisCDF_zero k).comp he).neg.div_const L
  apply tendsto_nhds_unique hlim
  have hf (s : ℝ) : (∫ t in 0..s, poissonJIntegrand δ x t) = F s-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
      ((continuous_poissonJIntegrand δ x).intervalIntegrable _ _)
  simp_rw [hf]
  simpa only [F,Real.exp_zero,mul_one,zero_sub,neg_div,neg_neg] using hF.sub_const (F 0)

end Chord

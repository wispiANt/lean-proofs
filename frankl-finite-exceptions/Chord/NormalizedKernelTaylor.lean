module

public import Chord.NormalizedKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Uniform Taylor errors for the normalized kernel moments.
The factors are approximated before integration, so there is no
division by the small kernel argument. -/

open MeasureTheory Set

namespace Chord.AnalyticKernel

noncomputable def normalizedPsiTaylor (n : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (-a)^j/(j+1).factorial

theorem continuous_normalizedPsiTaylor (n : ℕ) : Continuous (normalizedPsiTaylor n) := by
  unfold normalizedPsiTaylor
  exact continuous_finsetSum _ (fun _ _ => (continuous_neg.pow _).div_const _)

theorem psi_one_nonneg_le_one {a : ℝ} (ha : 0 ≤ a) : psi 1 a ∈ Icc (0 : ℝ) 1 := by
  have hC : Continuous (fun r : ℝ => Real.exp (-a*r)) := by fun_prop
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => (Real.exp_pos _).le),?_⟩
  calc
    _ ≤ ∫ r in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hC.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
        (fun r hr => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hr.1))
    _ = 1 := by simp

noncomputable def normalizedMomentTaylorIntegral (j n : ℕ) (m a : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u^(j+1)*expTaylor n (-m*a*(1-u))*normalizedPsiTaylor n (a*u)

theorem normalizedMomentTaylorIntegral_error (j n : ℕ) {m a : ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) :
    let e := a^(n+1)/(n+1).factorial
    let q := a^(n+1)/(n+2).factorial
    |normalizedMoment j m a-normalizedMomentTaylorIntegral j n m a| ≤
      (e+(1+e)*q)/(j+2 : ℕ) := by
  let e : ℝ := a^(n+1)/(n+1).factorial
  let q : ℝ := a^(n+1)/(n+2).factorial
  let F (u : ℝ) := u^(j+1)*Real.exp (-m*a*(1-u))*psi 1 (a*u)
  let G (u : ℝ) := u^(j+1)*expTaylor n (-m*a*(1-u))*normalizedPsiTaylor n (a*u)
  let H (u : ℝ) := (e+(1+e)*q)*u^(j+1)
  have hE (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      |Real.exp (-m*a*(1-u))-expTaylor n (-m*a*(1-u))| ≤ e := by
    have hC : m*a*(1-u) ∈ Icc (0 : ℝ) a := by
      refine ⟨mul_nonneg (mul_nonneg hm.1 ha) (sub_nonneg.mpr hu.2),?_⟩
      calc
        _ ≤ a*(1-u) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha hm.2)
          (sub_nonneg.mpr hu.2)
        _ ≤ a := mul_le_of_le_one_right ha (by linarith only [hu.1])
    have ht := exp_neg_taylor_error n hC.1
    rw [show -(m*a*(1-u)) = -m*a*(1-u) by ring] at ht
    exact ht.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hC.1 hC.2 _) (Nat.cast_nonneg _))
  have hQ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      |psi 1 (a*u)-normalizedPsiTaylor n (a*u)| ≤ q := by
    exact (normalized_Y_error n (mul_nonneg ha hu.1)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha hu.1)
        (mul_le_of_le_one_right ha hu.2) _) (Nat.cast_nonneg _))
  have hpoint (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |F u-G u| ≤ H u := by
    let α := Real.exp (-m*a*(1-u))
    let α' := expTaylor n (-m*a*(1-u))
    let β := psi 1 (a*u)
    let β' := normalizedPsiTaylor n (a*u)
    have hα : |α-α'| ≤ e := hE u hu
    have hβ : |β-β'| ≤ q := hQ u hu
    have hα₁ : α ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.1) ha)
        (sub_nonneg.mpr hu.2))
    have hαpos : 0 < α := Real.exp_pos _
    have hβ₁ : β ∈ Icc (0 : ℝ) 1 := psi_one_nonneg_le_one (mul_nonneg ha hu.1)
    have ha' : |α'| ≤ 1+e := by
      rw [show α' = α-(α-α') by ring]
      exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_pos hαpos]) hα)
    have hp : |α*β-α'*β'| ≤ e+(1+e)*q := by
      rw [show α*β-α'*β' = (α-α')*β+α'*(β-β') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hβ₁.1]
      apply add_le_add
      · exact (mul_le_mul hα hβ₁.2 hβ₁.1 (by positivity : 0 ≤ e)).trans_eq (mul_one e)
      · exact mul_le_mul ha' hβ (abs_nonneg _) (by positivity : 0 ≤ 1+e)
    change |u^(j+1)*α*β-u^(j+1)*α'*β'| ≤ H u
    rw [show u^(j+1)*α*β-u^(j+1)*α'*β'=u^(j+1)*(α*β-α'*β') by ring,
      abs_mul,abs_of_nonneg (pow_nonneg hu.1 _)]
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hu.1 _)).trans_eq (mul_comm _ _)
  have hF : Continuous F := by
    have hψ : Continuous (fun y : ℝ => psi 1 y) := by
      unfold psi
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
    dsimp [F]
    exact (by fun_prop : Continuous (fun u : ℝ => u^(j+1)*Real.exp (-m*a*(1-u)))).mul
      (hψ.comp (continuous_const.mul continuous_id))
  have hG : Continuous G := by
    have hT : Continuous (fun u : ℝ => expTaylor n (-m*a*(1-u))) := by
      unfold expTaylor
      exact continuous_finsetSum _ (fun _ _ => by fun_prop)
    dsimp [G]
    exact ((continuous_id.pow _).mul hT).mul ((continuous_normalizedPsiTaylor n).comp
      (continuous_const.mul continuous_id))
  have hH : Continuous H := by dsimp [H]; fun_prop
  change |(∫ u in (0 : ℝ)..1, F u)-(∫ u in (0 : ℝ)..1, G u)| ≤ (e+(1+e)*q)/(j+2 : ℕ)
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have hle := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 by norm_num)
    ((hF.sub hG).norm.intervalIntegrable 0 1) (hH.intervalIntegrable 0 1)
    (fun u hu => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hpoint u hu)
  apply hle.trans_eq
  unfold H
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num [Nat.cast_add,div_eq_mul_inv,show (j : ℝ)+1+1=j+2 by ring]

end Chord.AnalyticKernel

module

public import Chord.LowerEOriginModel
public import Chord.ChordCurveWeight

@[expose] public section

/-! Identify the normalized certificate variables with the finite kernel. -/

open Set

namespace Chord.AnalyticKernel

noncomputable def curveW (d : ℕ) (m V s : ℝ) : ℝ :=
  (1+1/(d : ℝ))*V*curveTau d m V s

noncomputable def curveJ (m δ s : ℝ) : ℝ :=
  kernelRatio m s*(δ+1/(Real.exp s-1))

theorem curve_origin_variables (pos : Bool) (m δ a : ℝ) (ha : 0 < a) :
    let s := if pos then a else -a
    let t := lowerEOriginMean pos m
    let P := psi 1 a
    let K := normalizedMoment 0 t a
    let q := Real.exp (-(t*a))
    let dt := lowerEOriginMean pos δ
    0 < P ∧ 0 ≤ K ∧
      q*g m s = a^2*K ∧ |kernelRatio m s| = a*K/P ∧
      curveJ m δ s = K*(1-dt*a*P)/P^2 ∧
      (curveJ m δ s-1/2)/s = (if pos then 1 else -1)*(kernelEtaCore t a-dt*K*P)/P^2 := by
  intro s t P K q dt
  have hy : 0 < 1-Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hY := one_sub_exp_neg_eq_mul_psi a
  change 1-Real.exp (-a) = a*P at hY
  have hP : 0 < P := pos_of_mul_pos_right (hY ▸ hy) ha.le
  have hq : 0 < q := Real.exp_pos _
  have hs : s ≠ 0 := by cases pos <;> simp [s,ha.ne']
  have hK : q*g m s = a^2*K := by
    rw [← kernelMoment_eq_scaled 0 t a]
    cases pos
    · simpa only [s,t, q,lowerEOriginMean,Bool.false_eq_true,ite_false,neg_mul] using
        kernelMoment_zero_neg m a
    · simpa only [s,t,q,lowerEOriginMean,ite_true,neg_mul] using kernelMoment_zero_pos m a
  have hK₀ : 0 ≤ K :=
    nonneg_of_mul_nonneg_right (hK ▸ mul_nonneg hq.le (g_nonneg m s)) (sq_pos_of_pos ha)
  have hI : q*integrand m s = (if pos then 1 else -1)*(a*P) := by
    cases pos
    · simp only [s,q,t,lowerEOriginMean,Bool.false_eq_true,ite_false,integrand]
      rw [← mul_assoc,← Real.exp_add,show -(m*a)+ -m * -a=0 by ring,Real.exp_zero,one_mul]
      linarith only [hY]
    · simp only [s,q,t,lowerEOriginMean,ite_true,integrand,one_mul]
      rw [← mul_assoc,← Real.exp_add,show -((1-m)*a)+ -m*a = -a by ring,
        mul_sub,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero]
      exact hY
  have hR : kernelRatio m s = (if pos then 1 else -1)*a*K/P := by
    unfold kernelRatio
    rw [← mul_div_mul_left _ _ hq.ne', hK, hI]
    cases pos <;> simp only [ite_true,Bool.false_eq_true,ite_false,one_mul] <;>
      field_simp [ha.ne',hP.ne'] <;> ring
  have hRabs : |kernelRatio m s| = a*K/P := by
    rw [hR]
    have hh : 0 ≤ a*K/P := div_nonneg (mul_nonneg ha.le hK₀) hP.le
    cases pos
    · simpa only [Bool.false_eq_true,ite_false,neg_one_mul,neg_mul,neg_div,abs_neg,one_mul] using abs_of_nonneg hh
    · simpa only [ite_true,one_mul] using abs_of_nonneg hh
  have hJ : curveJ m δ s = K*(1-dt*a*P)/P^2 := by
    unfold curveJ
    rw [hR]
    cases pos
    · have he : Real.exp (-a)-1 = -(a*P) := by linarith only [hY]
      simp only [s,dt,lowerEOriginMean,Bool.false_eq_true,ite_false]
      rw [he]
      field_simp [ha.ne',hP.ne']
      ring
    · have hex := Real.exp_pos a
      have hY' : Real.exp a - 1 = Real.exp a*(a*P) := by
        rw [← hY,mul_sub,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero]
      have he : Real.exp a*(1-a*P) = 1 := by linarith only [hY']
      simp only [s,dt,lowerEOriginMean,ite_true,one_mul]
      rw [hY']
      have hz : 1/Real.exp a = 1-a*P := by
        apply (div_eq_iff hex.ne').mpr
        linarith only [he]
      rw [show 1/(Real.exp a*(a*P)) = (1/Real.exp a)/(a*P) by ring,hz]
      field_simp [ha.ne',hP.ne']
      ring
  refine ⟨hP,hK₀,hK,hRabs,hJ,?_⟩
  rw [hJ, kernelEtaCore]
  change (K*(1-dt*a*P)/P^2-1/2)/s =
    (if pos then 1 else -1)*((K-P^2/2)/a-dt*K*P)/P^2
  cases pos <;> simp only [s,ite_true,Bool.false_eq_true,ite_false,one_mul] <;>
    field_simp [ha.ne',hP.ne'] <;> ring

end Chord.AnalyticKernel

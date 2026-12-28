module

public import Chord.NormalizedKernelTaylor
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Exact rational coefficients for the Taylor-integrated normalized
kernel moments. -/

open MeasureTheory

namespace Chord.AnalyticKernel

noncomputable def normalizedMomentTaylor (j n : ℕ) (m a : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1),
    ((-m*a)^p/(p.factorial : ℝ))*((-a)^q/((q+1).factorial : ℝ))*
      ∑ k ∈ Finset.range (p+1),
        (-1 : ℝ)^k*(p.choose k : ℝ)/(j+q+k+2 : ℕ)

private theorem integral_normalized_monomial (j q p : ℕ) :
    (∫ u in (0 : ℝ)..1, u^(j+1+q)*(1-u)^p) =
      ∑ k ∈ Finset.range (p+1), (-1 : ℝ)^k*(p.choose k : ℝ)/(j+q+k+2 : ℕ) := by
  have hp (x : ℝ) : (1-x)^p =
      ∑ k ∈ Finset.range (p+1), (-1 : ℝ)^k*x^k*(p.choose k : ℝ) := by
    rw [sub_eq_add_neg,add_comm,add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    have he : (-x)^k = (-1 : ℝ)^k*x^k := by rw [← mul_pow,neg_one_mul]
    rw [he,one_pow,mul_one]
  simp_rw [hp,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    have he (u : ℝ) : u^(j+1+q)*((-1 : ℝ)^k*u^k*(p.choose k : ℝ)) =
        ((-1 : ℝ)^k*(p.choose k : ℝ))*u^(j+q+k+1) := by
      rw [show j+q+k+1=(j+1+q)+k by omega,pow_add]
      ring
    simp_rw [he,intervalIntegral.integral_const_mul,integral_pow]
    rw [show j+q+k+1+1 = j+q+k+2 by omega]
    norm_num [div_eq_mul_inv,mul_assoc,show (j : ℝ)+q+k+1+1=j+q+k+2 by ring]
  · intro k hk
    exact (by fun_prop : Continuous (fun u : ℝ =>
      u^(j+1+q)*((-1 : ℝ)^k*u^k*(p.choose k : ℝ)))).intervalIntegrable _ _

theorem normalizedMomentTaylor_eq_integral (j n : ℕ) (m a : ℝ) :
    normalizedMomentTaylor j n m a = normalizedMomentTaylorIntegral j n m a := by
  have he (u : ℝ) :
      u^(j+1)*expTaylor n (-m*a*(1-u))*normalizedPsiTaylor n (a*u) =
        ∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (n+1),
          (((-m*a)^p/(p.factorial : ℝ))*((-a)^q/((q+1).factorial : ℝ)))*
            (u^(j+1+q)*(1-u)^p) := by
    unfold normalizedPsiTaylor expTaylor
    have he (A B : ℝ) : u^(j+1)*A*B = A*(u^(j+1)*B) := by ring
    rw [he,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [show -(a*u)=(-a)*u by ring,mul_pow,mul_pow,pow_add]
    ring
  unfold normalizedMomentTaylorIntegral normalizedMomentTaylor
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [intervalIntegral.integral_const_mul,integral_normalized_monomial]
    · intro q hq
      exact (by fun_prop : Continuous (fun u : ℝ =>
        (((-m*a)^p/(p.factorial : ℝ))*((-a)^q/((q+1).factorial : ℝ)))*
          (u^(j+1+q)*(1-u)^p))).intervalIntegrable _ _
  · intro p hp
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun q _ => by fun_prop)

theorem normalizedMomentTaylor_error (j n : ℕ) {m a : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) :
    let e := a^(n+1)/(n+1).factorial
    let q := a^(n+1)/(n+2).factorial
    |normalizedMoment j m a-normalizedMomentTaylor j n m a| ≤
      (e+(1+e)*q)/(j+2 : ℕ) := by
  rw [normalizedMomentTaylor_eq_integral]
  exact normalizedMomentTaylorIntegral_error j n hm ha

end Chord.AnalyticKernel

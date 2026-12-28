module

public import Chord.NormalizedKernel
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord.AnalyticKernel

noncomputable def ecDenominator (a P K q ν : ℝ) : ℝ :=
  P^2*(q+ν*a^2*K)

noncomputable def lowerENumerator (a P K E q ν V A A₁ dt side lower : ℝ) : ℝ :=
  let W := 1-dt*a*P
  (side*(E-dt*K*P)-lower*P^2+A*(K*W-P^2-K*P)-A₁*a*K*P)*(q+ν*a^2*K)+
    A*V*a^2*K*P^2

noncomputable def upperENumerator (a P K E q ν V A A₁ dt side upper : ℝ) : ℝ :=
  let W := 1-dt*a*P
  (upper*P^2-side*(E-dt*K*P)+A*(K*W-P^2-K*P)-A₁*a*K*P)*(q+ν*a^2*K)+
    A*V*a^2*K*P^2

noncomputable def cNumerator (a P K q ν V A A₁ dt signedE κ : ℝ) : ℝ :=
  let W := 1-dt*a*P
  ((2-A)*(P^2-K*W+K*P)-A₁*a*K*P+(signedE-κ)*P^2)*(q+ν*a^2*K)+
    A*V*a^2*K*P^2

theorem lowerE_integrand_nonneg_of_numerator {a P K E q ν V A A₁ dt side lower w : ℝ}
    (hP : 0 < P) (hQ : 0 < q+ν*a^2*K) (hA : 0 ≤ A)
    (hw : V*a^2*K/(q+ν*a^2*K) ≤ w)
    (h : 0 ≤ lowerENumerator a P K E q ν V A A₁ dt side lower) :
    let j := K*(1-dt*a*P)/P^2
    let B := 1-j+K/P
    let η := side*(E-dt*K*P)/P^2
    0 ≤ η-lower+A*(w-B)-A₁*a*K/P := by
  let j := K*(1-dt*a*P)/P^2
  let B := 1-j+K/P
  let η := side*(E-dt*K*P)/P^2
  let w₀ := V*a^2*K/(q+ν*a^2*K)
  have hD : 0 < ecDenominator a P K q ν := mul_pos (sq_pos_of_pos hP) hQ
  have he : lowerENumerator a P K E q ν V A A₁ dt side lower =
      ecDenominator a P K q ν*(η-lower+A*(w₀-B)-A₁*a*K/P) := by
    unfold lowerENumerator ecDenominator η B j w₀
    generalize q+ν*a^2*K = D at *
    field_simp [hP.ne',hQ.ne']
    ring
  rw [he] at h
  exact (nonneg_of_mul_nonneg_right h hD).trans
    (by linarith only [mul_le_mul_of_nonneg_left hw hA])

theorem upperE_integrand_nonneg_of_numerator {a P K E q ν V A A₁ dt side upper w : ℝ}
    (hP : 0 < P) (hQ : 0 < q+ν*a^2*K) (hA : 0 ≤ A)
    (hw : V*a^2*K/(q+ν*a^2*K) ≤ w)
    (h : 0 ≤ upperENumerator a P K E q ν V A A₁ dt side upper) :
    let j := K*(1-dt*a*P)/P^2
    let B := 1-j+K/P
    let η := side*(E-dt*K*P)/P^2
    0 ≤ upper-η+A*(w-B)-A₁*a*K/P := by
  let j := K*(1-dt*a*P)/P^2
  let B := 1-j+K/P
  let η := side*(E-dt*K*P)/P^2
  let w₀ := V*a^2*K/(q+ν*a^2*K)
  have hD : 0 < ecDenominator a P K q ν := mul_pos (sq_pos_of_pos hP) hQ
  have he : upperENumerator a P K E q ν V A A₁ dt side upper =
      ecDenominator a P K q ν*(upper-η+A*(w₀-B)-A₁*a*K/P) := by
    unfold upperENumerator ecDenominator η B j w₀
    generalize q+ν*a^2*K = D at *
    field_simp [hP.ne',hQ.ne']
    ring
  rw [he] at h
  exact (nonneg_of_mul_nonneg_right h hD).trans
    (by linarith only [mul_le_mul_of_nonneg_left hw hA])

theorem c_integrand_nonneg_of_numerator {a P K q ν V A A₁ dt signedE κ w : ℝ}
    (hP : 0 < P) (hQ : 0 < q+ν*a^2*K) (hA : 0 ≤ A)
    (hw : V*a^2*K/(q+ν*a^2*K) ≤ w)
    (h : 0 ≤ cNumerator a P K q ν V A A₁ dt signedE κ) :
    let j := K*(1-dt*a*P)/P^2
    let B := 1-j+K/P
    0 ≤ (2-A)*B+A*w-A₁*a*K/P+signedE-κ := by
  let j := K*(1-dt*a*P)/P^2
  let B := 1-j+K/P
  let w₀ := V*a^2*K/(q+ν*a^2*K)
  have hD : 0 < ecDenominator a P K q ν := mul_pos (sq_pos_of_pos hP) hQ
  have he : cNumerator a P K q ν V A A₁ dt signedE κ =
      ecDenominator a P K q ν*((2-A)*B+A*w₀-A₁*a*K/P+signedE-κ) := by
    unfold cNumerator ecDenominator B j w₀
    generalize q+ν*a^2*K = D at *
    field_simp [hP.ne',hQ.ne']
    ring
  rw [he] at h
  exact (nonneg_of_mul_nonneg_right h hD).trans
    (by linarith only [mul_le_mul_of_nonneg_left hw hA])

end Chord.AnalyticKernel

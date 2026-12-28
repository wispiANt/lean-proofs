module

public import Chord.KernelECCertificates

@[expose] public section

/-! Denominator clearing on the compact rectangles away from zero.
The input K is the kernel multiplied by q and by the positive
mean complement R. -/

namespace Chord.AnalyticKernel

noncomputable def compactECCommon (a Y K q R ν A A₁ dt : ℝ) : ℝ :=
  let W := 1-dt*Y
  A*(a*K*W-a*R*Y^2-K*Y)-A₁*a*K*Y

noncomputable def compactENumerator
    (a Y K q R ν V A A₁ dt side target : ℝ) : ℝ :=
  let W := 1-dt*Y
  let D := R*q+ν*K
  (side*(2*K*W-R*Y^2)-2*a*target*R*Y^2+2*compactECCommon a Y K q R ν A A₁ dt)*D+
    2*a*R*Y^2*A*V*K

noncomputable def compactCNumerator
    (a Y K q R ν V A A₁ dt signedE κ : ℝ) : ℝ :=
  let W := 1-dt*Y
  let D := R*q+ν*K
  ((2-A)*(a*R*Y^2-a*K*W+K*Y)-A₁*a*K*Y+a*R*(signedE-κ)*Y^2)*D+
    a*R*Y^2*A*V*K

theorem compactE_integrand_nonneg_of_numerator {a Y K q R ν V A A₁ dt side target w : ℝ}
    (ha : 0 < a) (hY : 0 < Y) (hR : 0 < R) (hD : 0 < R*q+ν*K)
    (hA : 0 ≤ A) (hw : V*K/(R*q+ν*K) ≤ w)
    (h : 0 ≤ compactENumerator a Y K q R ν V A A₁ dt side target) :
    let j := K*(1-dt*Y)/(R*Y^2)
    let B := 1-j+K/(R*a*Y)
    let η := side*(j-1/2)/a
    0 ≤ η-target+A*(w-B)-A₁*K/(R*Y) := by
  intro j B η
  let D := R*q+ν*K
  let w₀ := V*K/D
  let C := 2*a*R*Y^2*D
  have hp : 0 < C := by
    change 0 < 2*a*R*Y^2*(R*q+ν*K)
    positivity
  have he : compactENumerator a Y K q R ν V A A₁ dt side target =
      C*(η-target+A*(w₀-B)-A₁*K/(R*Y)) := by
    unfold compactENumerator compactECCommon C w₀ η B j D
    generalize R*q+ν*K = Z at *
    field_simp [ha.ne',hY.ne',hR.ne',hD.ne']
    ring
  rw [he] at h
  exact (nonneg_of_mul_nonneg_right h hp).trans
    (by linarith only [mul_le_mul_of_nonneg_left hw hA])

theorem compactC_integrand_nonneg_of_numerator {a Y K q R ν V A A₁ dt signedE κ w : ℝ}
    (ha : 0 < a) (hY : 0 < Y) (hR : 0 < R) (hD : 0 < R*q+ν*K)
    (hA : 0 ≤ A) (hw : V*K/(R*q+ν*K) ≤ w)
    (h : 0 ≤ compactCNumerator a Y K q R ν V A A₁ dt signedE κ) :
    let j := K*(1-dt*Y)/(R*Y^2)
    let B := 1-j+K/(R*a*Y)
    0 ≤ (2-A)*B+A*w-A₁*K/(R*Y)+signedE-κ := by
  intro j B
  let D := R*q+ν*K
  let w₀ := V*K/D
  let C := a*R*Y^2*D
  have hp : 0 < C := by
    change 0 < a*R*Y^2*(R*q+ν*K)
    positivity
  have he : compactCNumerator a Y K q R ν V A A₁ dt signedE κ =
      C*((2-A)*B+A*w₀-A₁*K/(R*Y)+signedE-κ) := by
    unfold compactCNumerator C w₀ B j D
    generalize R*q+ν*K = Z at *
    field_simp [ha.ne',hY.ne',hR.ne',hD.ne']
    ring
  rw [he] at h
  exact (nonneg_of_mul_nonneg_right h hp).trans
    (by linarith only [mul_le_mul_of_nonneg_left hw hA])

end Chord.AnalyticKernel

module

public import Chord.KernelECCertificates

@[expose] public section

/-! Denominator clearing for the two pointwise mean-slope bounds and
the first curvature bound. -/

namespace Chord.AnalyticKernel

noncomputable def curvatureFirstNumerator (a P K q ν V A₀ A₁ F m dt κ : ℝ) : ℝ :=
  let W := 1-dt*a*P
  let A := A₀+A₁*a
  let H := A₀+2*A₁*a+F
  (K*((κ-1)*P^2+2*K*W)-K*(P^2+(1-m)*a*K*P-K)+A*P*(K*W-P^2)-H*K*P^2)*
      (q+ν*a^2*K)+A*V*a^2*K*P^3

theorem curvatureFirst_nonneg_of_numerator {a P K q ν V A₀ A₁ F m dt κ w : ℝ}
    (ha : 0 < a) (hP : 0 < P) (hD : 0 < q+ν*a^2*K) (hA : 0 ≤ A₀+A₁*a)
    (hw : V*a^2*K/(q+ν*a^2*K) ≤ w)
    (h : 0 ≤ curvatureFirstNumerator a P K q ν V A₀ A₁ F m dt κ) :
    let ϱ := a*K/P
    let ϱ' := 1+(1-m)*ϱ-K/P^2
    let j := K*(1-dt*a*P)/P^2
    0 ≤ (κ-1+2*j)*ϱ-ϱ*ϱ'+a*(A₀+A₁*a)*(w-1+j)-(A₀+2*A₁*a+F)*ϱ := by
  let ϱ := a*K/P
  let ϱ' := 1+(1-m)*ϱ-K/P^2
  let j := K*(1-dt*a*P)/P^2
  let A := A₀+A₁*a
  let H := A₀+2*A₁*a+F
  let w₀ := V*a^2*K/(q+ν*a^2*K)
  let D := q+ν*a^2*K
  let Q := P^3*D/a
  have hQ : 0 < Q := div_pos (mul_pos (pow_pos hP _) hD) ha
  have he : curvatureFirstNumerator a P K q ν V A₀ A₁ F m dt κ =
      Q*((κ-1+2*j)*ϱ-ϱ*ϱ'+a*A*(w₀-1+j)-H*ϱ) := by
    unfold Q w₀ D A H curvatureFirstNumerator ϱ' ϱ j
    generalize q+ν*a^2*K = B at *
    field_simp [ha.ne',hP.ne',hD.ne']
    ring
  rw [he] at h
  change 0 ≤ (κ-1+2*j)*ϱ-ϱ*ϱ'+a*A*(w-1+j)-H*ϱ
  exact (nonneg_of_mul_nonneg_right h hQ).trans
    (by linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg ha.le hA)])

end Chord.AnalyticKernel

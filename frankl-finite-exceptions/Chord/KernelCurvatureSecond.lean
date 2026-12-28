module

public import Chord.KernelMKCertificates

@[expose] public section

/-! The polynomial test for the second curvature integrand on the
negative half-line. -/

namespace Chord.AnalyticKernel

noncomputable def curvatureSecondNumerator
    (a P K q ν V b₀ b₂ m δ κ : ℝ) : ℝ :=
  let Y := a*P
  let W := 1-δ*Y
  let A := 3*δ+2-m
  let H := 3-A*Y+δ*(δ+1-m)*Y^2
  let Q := P^2-2*K+(2-m)*a*K*P
  let R := P^2+(1-m)*a*K*P-K
  let D := q+ν*a^2*K
  let F := b₀+b₂*a^2
  let F' := 2*b₂*a
  let J' := Q*W-δ*K*(1-Y)*a*P
  (F'*(K*W-P^2-R)*a*P^3-2*b₂*a^2*K*P^4+
    (F+2-κ)*J'*P^2-2*K*Q*H-K^2*(-A+2*δ*(δ+1-m)*Y)*(1-Y)*a*P)*D^2+
    F'*V*a^3*K*P^5*D+F*V*a^2*P^6*q

theorem curvatureSecond_nonneg_of_numerator
    {a P K q ν V b₀ b₂ m δ κ w w' : ℝ}
    (ha : 0 < a) (hP : 0 < P) (hD : 0 < q+ν*a^2*K)
    (hb₀ : 0 ≤ b₀) (hb₂ : 0 ≤ b₂)
    (hw : V*a^2*K/(q+ν*a^2*K) ≤ w)
    (hw' : V*a*P*q/(q+ν*a^2*K)^2 ≤ w')
    (h : 0 ≤ curvatureSecondNumerator a P K q ν V b₀ b₂ m δ κ) :
    let Y := a*P
    let Q := K/P^2
    let R := a*K/P
    let Q' := (1-2*Q+(2-m)*R)/Y
    let R' := 1+(1-m)*R-Q
    let j := Q*(1-δ*Y)
    let j' := Q'*(1-δ*Y)-δ*Q*(1-Y)
    let H := 3-(3*δ+2-m)*Y+δ*(δ+1-m)*Y^2
    let H' := 2*Q*Q'*H+Q^2*(-(3*δ+2-m)+2*δ*(δ+1-m)*Y)*(1-Y)
    let F := b₀+b₂*a^2
    let F' := 2*b₂*a
    0 ≤ F'*(w-1+j)+F*(w'+j')-H'+(2-κ)*j'-R'*F'-R*(2*b₂) := by
  intro Y Q R Q' R' j j' H H' F F'
  let D := q+ν*a^2*K
  let w₀ := V*a^2*K/D
  let w₁ := V*a*P*q/D^2
  let den := a*P^5*D^2
  have hden : 0 < den := mul_pos (mul_pos ha (pow_pos hP _)) (pow_pos hD _)
  have he : curvatureSecondNumerator a P K q ν V b₀ b₂ m δ κ =
      den*(F'*(w₀-1+j)+F*(w₁+j')-H'+(2-κ)*j'-R'*F'-R*(2*b₂)) := by
    dsimp only [curvatureSecondNumerator,den,w₀,w₁,D]
    dsimp only [H',j',R',j,Q',Q,R,H,Y,F',F]
    generalize q+ν*a^2*K = den₀ at *
    field_simp [ha.ne',hP.ne',hD.ne']
    ring
  rw [he] at h
  have hF : 0 ≤ F := add_nonneg hb₀ (mul_nonneg hb₂ (sq_nonneg _))
  have hF' : 0 ≤ F' := mul_nonneg (mul_nonneg (by norm_num) hb₂) ha.le
  exact (nonneg_of_mul_nonneg_right h hden).trans
    (by linarith only [mul_le_mul_of_nonneg_left hw hF',mul_le_mul_of_nonneg_left hw' hF])

end Chord.AnalyticKernel

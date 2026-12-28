module

public import Chord.CertificatePolynomial
public import Chord.KernelCurvatureSecond

@[expose] public section

/-! Compact negative curvature numerators. In these rectangles the
argument stays positive, so the normalized kernel powers are
cleared by multiplying by a^4. The input k includes the factor
1-m, so the numerators also clear powers of that factor. -/

namespace Chord.AnalyticKernel

inductive CompactCurvatureInput where
  | a | y | k | q | cap | variance | mean | deficit | κ | a₀ | a₁ | b₀ | b₂

abbrev PackedCompactCurvatureP := Chord.Packing.PackedRationalRectangle.CertificatePolynomial CompactCurvatureInput

def compactCurvatureFirstPolynomial : PackedCompactCurvatureP :=
  let a : PackedCompactCurvatureP := .input .a
  let Y : PackedCompactCurvatureP := .input .y
  let K : PackedCompactCurvatureP := .input .k
  let q : PackedCompactCurvatureP := .input .q
  let R : PackedCompactCurvatureP := 1-.input .mean
  let D := R*q+.input .cap*K
  let A₀ : PackedCompactCurvatureP := .input .a₀
  let A₁ : PackedCompactCurvatureP := .input .a₁
  let A := A₀+A₁*a
  let F := .input .b₀+.input .b₂*a^2
  let W := 1-.input .deficit*Y
  let Rnum := R*Y^2+R*K*Y-K
  (K*((.input .κ-1)*R*Y^2+2*K*W)-K*Rnum+
    A*a*Y*R*(K*W-R*Y^2)-(A₀+2*A₁*a+F)*K*R*Y^2)*D+
    A*.input .variance*a*K*R^2*Y^3

def compactCurvatureSecondPolynomial : PackedCompactCurvatureP :=
  let a : PackedCompactCurvatureP := .input .a
  let Y : PackedCompactCurvatureP := .input .y
  let K : PackedCompactCurvatureP := .input .k
  let q : PackedCompactCurvatureP := .input .q
  let V : PackedCompactCurvatureP := .input .variance
  let m : PackedCompactCurvatureP := .input .mean
  let δ : PackedCompactCurvatureP := .input .deficit
  let b₂ : PackedCompactCurvatureP := .input .b₂
  let R := 1-m
  let D := R*q+.input .cap*K
  let W := 1-δ*Y
  let B := 3*δ+2-m
  let H := 3-B*Y+δ*(δ+1-m)*Y^2
  let Q := R*Y^2-2*K+(2-m)*K*Y
  let Rnum := R*Y^2+R*K*Y-K
  let F := .input .b₀+b₂*a^2
  let F' := 2*b₂*a
  let J' := Q*W-δ*K*(1-Y)*Y
  (F'*(K*W-R*Y^2-Rnum)*Y^3*R-2*b₂*K*R*Y^4+
    (F+2-.input .κ)*J'*Y^2*R-2*K*Q*H-K^2*(-B+2*δ*(δ+1-m)*Y)*(1-Y)*Y)*D^2 +
    F'*V*K*Y^5*D*R^2+F*V*Y^6*q*R^4

open Chord.Packing.PackedRationalRectangle.CertificatePolynomial

theorem compactCurvatureFirstPolynomial_value (f : CompactCurvatureInput → ℝ)
    (ha : f .a ≠ 0) (hR : 1-f .mean ≠ 0) :
    compactCurvatureFirstPolynomial.realValue f =
      (f .a)^4*(1-f .mean)^3*
        curvatureFirstNumerator (f .a) (f .y/f .a) (f .k/((1-f .mean)*(f .a)^2))
        (f .q) (f .cap) (f .variance) (f .a₀) (f .a₁) (f .b₀+f .b₂*(f .a)^2)
        (f .mean) (f .deficit) (f .κ) := by
  unfold compactCurvatureFirstPolynomial curvatureFirstNumerator
  simp only [realValue_add,realValue_sub,realValue_mul,realValue_pow,realValue_literal,realValue]
  norm_num
  field_simp [ha,hR] <;> ring

theorem compactCurvatureSecondPolynomial_value (f : CompactCurvatureInput → ℝ)
    (ha : f .a ≠ 0) (hR : 1-f .mean ≠ 0) :
    compactCurvatureSecondPolynomial.realValue f =
      (f .a)^4*(1-f .mean)^4*
        curvatureSecondNumerator (f .a) (f .y/f .a) (f .k/((1-f .mean)*(f .a)^2))
        (f .q) (f .cap) (f .variance) (f .b₀) (f .b₂) (f .mean) (f .deficit) (f .κ) := by
  unfold compactCurvatureSecondPolynomial curvatureSecondNumerator
  simp only [realValue_add,realValue_neg,realValue_sub,realValue_mul,realValue_pow,
    realValue_literal,realValue]
  norm_num
  field_simp [ha,hR] <;> ring

end Chord.AnalyticKernel

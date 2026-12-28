module

public import Chord.CertificatePolynomial
public import Chord.KernelECCompactCertificates

@[expose] public section

/-! Compact E and C numerators as certificate polynomials.
The same evaluator handles both signs and all mean bands. -/

namespace Chord.AnalyticKernel

open Chord.Packing.PackedRationalRectangle

inductive CompactECInput where
  | a | Y | K | q | R | cap | variance | intercept | slope | deficitTerm | signedE | curvature
  deriving DecidableEq

abbrev PackedCompactECPolynomialP := CertificatePolynomial CompactECInput

def correction (A A₁ a Y K R W : PackedCompactECPolynomialP) : PackedCompactECPolynomialP := A*(a*K*W-a*R*Y^2-K*Y)-A₁*a*K*Y

def compactEPolynomial (side : ℚ) : PackedCompactECPolynomialP :=
  let a : PackedCompactECPolynomialP := .input .a
  let Y : PackedCompactECPolynomialP := .input .Y
  let K : PackedCompactECPolynomialP := .input .K
  let q : PackedCompactECPolynomialP := .input .q
  let R : PackedCompactECPolynomialP := .input .R
  let ν : PackedCompactECPolynomialP := .input .cap
  let V : PackedCompactECPolynomialP := .input .variance
  let A₁ : PackedCompactECPolynomialP := .input .slope
  let A := .input .intercept+a*A₁
  let dt : PackedCompactECPolynomialP := .input .deficitTerm
  let target : PackedCompactECPolynomialP := .input .signedE
  let W := 1-dt*Y
  let D := R*q+ν*K
  (.scalar side*(2*K*W-R*Y^2)-2*a*target*R*Y^2+2*correction A A₁ a Y K R W)*D+
    2*a*R*Y^2*A*V*K

def compactCPolynomial : PackedCompactECPolynomialP :=
  let a : PackedCompactECPolynomialP := .input .a
  let Y : PackedCompactECPolynomialP := .input .Y
  let K : PackedCompactECPolynomialP := .input .K
  let q : PackedCompactECPolynomialP := .input .q
  let R : PackedCompactECPolynomialP := .input .R
  let ν : PackedCompactECPolynomialP := .input .cap
  let V : PackedCompactECPolynomialP := .input .variance
  let A₁ : PackedCompactECPolynomialP := .input .slope
  let A := .input .intercept+a*A₁
  let dt : PackedCompactECPolynomialP := .input .deficitTerm
  let signedE : PackedCompactECPolynomialP := .input .signedE
  let κ : PackedCompactECPolynomialP := .input .curvature
  let W := 1-dt*Y
  let D := R*q+ν*K
  ((2-A)*(a*R*Y^2-a*K*W+K*Y)-A₁*a*K*Y+a*R*(signedE-κ)*Y^2)*D+a*R*Y^2*A*V*K

theorem compactEPolynomial_value (side : ℚ) (f : CompactECInput → ℝ) :
    (compactEPolynomial side).realValue f =
      compactENumerator (f .a) (f .Y) (f .K) (f .q) (f .R) (f .cap) (f .variance)
        (f .intercept+f .a*f .slope) (f .slope) (f .deficitTerm) side (f .signedE) := by
  unfold compactEPolynomial correction compactENumerator compactECCommon
  simp only [CertificatePolynomial.realValue_add,CertificatePolynomial.realValue_sub,
    CertificatePolynomial.realValue_mul,CertificatePolynomial.realValue_pow,
    CertificatePolynomial.realValue_literal,CertificatePolynomial.realValue]
  norm_num

theorem compactCPolynomial_value (f : CompactECInput → ℝ) :
    compactCPolynomial.realValue f =
      compactCNumerator (f .a) (f .Y) (f .K) (f .q) (f .R) (f .cap) (f .variance)
        (f .intercept+f .a*f .slope) (f .slope) (f .deficitTerm) (f .signedE) (f .curvature) := by
  unfold compactCPolynomial compactCNumerator
  simp only [CertificatePolynomial.realValue_add,CertificatePolynomial.realValue_sub,
    CertificatePolynomial.realValue_mul,CertificatePolynomial.realValue_pow,
    CertificatePolynomial.realValue_literal,CertificatePolynomial.realValue]
  norm_num

end Chord.AnalyticKernel

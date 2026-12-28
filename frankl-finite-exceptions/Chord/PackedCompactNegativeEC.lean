module

public import Chord.PackedCompactECPolynomial
public import Chord.PackedCompactCurvatureBox
public import Chord.ChordCompactECUse
public import Chord.UpperECOriginModel

@[expose] public section

/-! Compact negative-half E and C models, using rational polynomials
in the argument, mean, deficit and two entire-function inputs. -/

open Set Chord.Packing Chord.Packing.PackedRationalRectangle

namespace Chord.AnalyticKernel

inductive NegativeECTest
  | lowerE
  | upperE
  | curvature

structure NegativeECWeights where
  a₀ : ℚ
  a₀Slope : ℚ
  a₁ : ℚ
  a₁Slope : ℚ

def NegativeECTest.weights : NegativeECTest → NegativeECWeights
  | .lowerE => ⟨389/10000,129/10000,2/10000,34/10000⟩
  | .upperE => ⟨342/10000,-683/10000,35/10000,1017/10000⟩
  | .curvature => ⟨1683/10000,1171/10000,433/10000,1499/10000⟩

inductive CompactMeanBand
  | first
  | middle
  | last

noncomputable def CompactMeanBand.cap (b : CompactMeanBand) (m : ℝ) : ℝ :=
  match b with
  | .first => lowerEOriginCap m
  | .middle => (m+73/1000)*(1-m-73/1000)
  | .last => 1/4

abbrev PackedCompactNegativeECP := CertificatePolynomial CompactLowerEInput

namespace NegativeECVariables

def a : PackedCompactNegativeECP := .input .argument
def m : PackedCompactNegativeECP := .input .mean
def δ : PackedCompactNegativeECP := .input .deficit
def Y : PackedCompactNegativeECP := 1-.input .expNeg
def Ψ : PackedCompactNegativeECP := a*.input .moment

end NegativeECVariables
open NegativeECVariables

def CompactMeanBand.capPolynomial : CompactMeanBand → PackedCompactNegativeECP
  | .first => (.scalar (83/50)*m)*(1-.scalar (83/50)*m)
  | .middle => (m+.scalar (73/1000))*(1-m-.scalar (73/1000))
  | .last => .scalar (1/4)

def El : PackedCompactNegativeECP := .scalar (-38/100)+.scalar (472/1000)*δ+.scalar (155/1000)*m
def Eu : PackedCompactNegativeECP := (δ-(2-m)*.scalar (1/3))*.scalar (1/2)+.scalar (2/25)

def NegativeECTest.polynomial : NegativeECTest → CertificatePolynomial CompactECInput
  | .lowerE => compactEPolynomial (-1)
  | .upperE => compactEPolynomial 1
  | .curvature => compactCPolynomial

def NegativeECTest.inputModel (test : NegativeECTest) (band : CompactMeanBand) : CompactECInput → PackedCompactNegativeECP
  | .a => a
  | .Y => Y
  | .K => Ψ-Y
  | .q => 1-m*Ψ
  | .R => 1-m
  | .cap => band.capPolynomial
  | .variance => (1+δ)*(1-m)+.scalar (109/100)*m^2
  | .intercept => .scalar test.weights.a₀+.scalar test.weights.a₀Slope*m
  | .slope => .scalar test.weights.a₁+.scalar test.weights.a₁Slope*m
  | .deficitTerm => δ
  | .signedE => match test with
    | .lowerE => El
    | .upperE => -Eu
    | .curvature => -(a*Eu)
  | .curvature => .scalar (8/5)-.scalar (6/25)*m

def CompactLowerEBox.negativeECTarget (b : CompactLowerEBox) (test : NegativeECTest)
    (band : CompactMeanBand) : Enclosure :=
  test.polynomial.enclosure (fun i => (test.inputModel band i).enclosure b.inputs)

def CompactLowerEBox.negativeECAdjusted (b : CompactLowerEBox) (test : NegativeECTest)
    (band : CompactMeanBand) : PackedRationalRectangle :=
  let e := b.negativeECTarget test band
  e.approx.subtract (scalar e.error)

theorem CompactLowerEBox.negativeEC_nonneg {b : CompactLowerEBox} (hb : b.Valid)
    {test : NegativeECTest} {band : CompactMeanBand} {bits : ℕ}
    (hPacked : PackedSign (b.negativeECAdjusted test band) bits)
    {x y : ℝ} (hx : x ∈ Icc (b.a₀ : ℝ) (b.a₁ : ℝ)) (hy : y ∈ Icc (b.m₀ : ℝ) (b.m₁ : ℝ)) :
    let z : ℝ := if b.highDeficit then 28/25 else (2-y)/3
    0 ≤ test.polynomial.realValue
      (fun i => (test.inputModel band i).realValue (compactLowerENegativeInputs x y z)) :=
  CompactLowerEBox.certify_compact_model hb test.polynomial (test.inputModel band) hPacked hx hy

noncomputable def NegativeECTest.realInput (test : NegativeECTest) (band : CompactMeanBand)
    (x y z : ℝ) : CompactECInput → ℝ
  | .a => x
  | .Y => 1-Real.exp (-x)
  | .K => psi x y-(1-Real.exp (-x))
  | .q => Real.exp (-(y*x))
  | .R => 1-y
  | .cap => band.cap y
  | .variance => lowerEOriginVariance y z
  | .intercept => test.weights.a₀+test.weights.a₀Slope*y
  | .slope => test.weights.a₁+test.weights.a₁Slope*y
  | .deficitTerm => z
  | .signedE => match test with
    | .lowerE => lowerEBound y z
    | .upperE => -upperEBound y z
    | .curvature => -x*upperEBound y z
  | .curvature => 8/5-(6/25)*y

theorem NegativeECTest.inputModel_value (test : NegativeECTest) (band : CompactMeanBand) (x y z : ℝ) :
    (fun i => (test.inputModel band i).realValue (compactLowerENegativeInputs x y z)) =
      test.realInput band x y z := by
  funext i
  cases i <;> simp only [inputModel,realInput,a,m,δ,Y,Ψ,El,Eu,
    CertificatePolynomial.realValue_add,CertificatePolynomial.realValue_neg,
    CertificatePolynomial.realValue_sub,CertificatePolynomial.realValue_mul,
    CertificatePolynomial.realValue_pow,CertificatePolynomial.realValue,compactLowerENegativeInputs]
  · norm_num
  · rw [← psi_eq_dampedMoment]
    norm_num
  · rw [← psi_eq_dampedMoment]
    have h := mean_mul_psi x y
    rw [show -y*x = -(y*x) by ring] at h
    norm_num only [Rat.cast_one]
    linarith only [h]
  · norm_num
  · cases band <;> unfold CompactMeanBand.capPolynomial CompactMeanBand.cap lowerEOriginCap <;>
      simp only [CertificatePolynomial.realValue_add,CertificatePolynomial.realValue_sub,
        CertificatePolynomial.realValue_mul,CertificatePolynomial.realValue, m,compactLowerENegativeInputs] <;>
      norm_num <;> ring <;> simp
  · unfold lowerEOriginVariance
    norm_num
  · cases test <;> simp only [El,Eu,upperEBound,lowerEBound,a,m,δ,
      CertificatePolynomial.realValue_add,CertificatePolynomial.realValue_neg,CertificatePolynomial.realValue_sub,
      CertificatePolynomial.realValue_mul,CertificatePolynomial.realValue,compactLowerENegativeInputs] <;>
      norm_num <;> ring <;> simp
  · norm_num

end Chord.AnalyticKernel

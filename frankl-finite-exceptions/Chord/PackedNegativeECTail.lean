module

public import Chord.MeanDeficitInterpolation
public import Chord.PackedCompactNegativeEC
public import Chord.PackedPlainSign

@[expose] public section

/-! Exact polynomial tests for the negative E and C tails. They
bound a coefficient of the kernel ratio and its value at a lower
bound for the mean times the ratio. -/

open Set Chord.Packing Chord.Packing.PackedRationalRectangle

namespace Chord.AnalyticKernel

noncomputable def NegativeECTest.tailRatioCoefficient (test : NegativeECTest)
    (scale m δ x : ℝ) : ℝ :=
  let A₀ : ℝ := test.weights.a₀+test.weights.a₀Slope*m
  let A₁ : ℝ := test.weights.a₁+test.weights.a₁Slope*m
  let A := A₀*x+A₁
  let common := A*(scale*(1+δ)+1-δ-x)-A₁*x
  match test with
  | .lowerE => common-x^2*(101/100-δ)
  | .upperE => common+x^2*(1-δ)
  | .curvature => common+2*x*(δ-101/100+x)

noncomputable def NegativeECTest.tailConstant (test : NegativeECTest) (m δ x : ℝ) : ℝ :=
  let A₀ : ℝ := test.weights.a₀+test.weights.a₀Slope*m
  let A₁ : ℝ := test.weights.a₁+test.weights.a₁Slope*m
  let A := A₀*x+A₁
  match test with
  | .lowerE => x^2/2-x*lowerEBound m δ-A
  | .upperE => x*upperEBound m δ-x^2/2-A
  | .curvature => x*(2/5+(6/25)*m)-upperEBound m δ-A

abbrev PackedNegativeECTailP := CertificatePolynomial CompactLowerEInput

def NegativeECTest.tailPolynomial (test : NegativeECTest) (scale ratioFloor : ℚ) (coeffOnly : Bool) : PackedNegativeECTailP :=
  let x : PackedNegativeECTailP := .input .argument
  let m : PackedNegativeECTailP := .input .mean
  let δ : PackedNegativeECTailP := .input .deficit
  let A₀ := (.scalar test.weights.a₀ : PackedNegativeECTailP)+.scalar test.weights.a₀Slope*m
  let A₁ := (.scalar test.weights.a₁ : PackedNegativeECTailP)+.scalar test.weights.a₁Slope*m
  let A := A₀*x+A₁
  let common := A*(.scalar scale*(1+δ)+1-δ-x)-A₁*x
  let C := match test with
    | .lowerE => common-x^2*(.scalar (101/100)-δ)
    | .upperE => common+x^2*(1-δ)
    | .curvature => common+2*x*(δ-.scalar (101/100)+x)
  let El := (.scalar (-38/100) : PackedNegativeECTailP)+.scalar (472/1000)*δ+.scalar (155/1000)*m
  let Eh := (δ-(2-m)*.scalar (1/3))*.scalar (1/2)+.scalar (2/25)
  let B := match test with
    | .lowerE => x^2*.scalar (1/2)-x*El-A
    | .upperE => x*Eh-x^2*.scalar (1/2)-A
    | .curvature => x*(.scalar (2/5)+.scalar (6/25)*m)-Eh-A
  if coeffOnly then C else .scalar ratioFloor*C+m*B

def tailECInputs (x m δ : ℝ) : CompactLowerEInput → ℝ
  | .argument => x
  | .mean => m
  | .deficit => δ
  | _ => 0

theorem NegativeECTest.tailPolynomial_value (test : NegativeECTest) (scale ratioFloor : ℚ)
    (coeffOnly : Bool) (x m δ : ℝ) :
    (test.tailPolynomial scale ratioFloor coeffOnly).realValue (tailECInputs x m δ) =
      if coeffOnly then test.tailRatioCoefficient scale m δ x else
        (ratioFloor : ℝ)*test.tailRatioCoefficient scale m δ x+m*test.tailConstant m δ x := by
  cases test <;> cases coeffOnly <;>
    simp only [tailPolynomial,tailRatioCoefficient,tailConstant,lowerEBound,upperEBound,
      CertificatePolynomial.realValue_add,CertificatePolynomial.realValue_sub,
      CertificatePolynomial.realValue_mul,CertificatePolynomial.realValue_pow,
      CertificatePolynomial.realValue_literal,CertificatePolynomial.realValue,
      tailECInputs,Bool.false_eq_true,ite_false,ite_true,
      Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one] <;> ring

def CompactLowerEBox.tailECEnclosures (b : CompactLowerEBox) : CompactLowerEInput → Enclosure
  | .argument => b.argument
  | .mean => b.mean
  | .deficit => b.deficit
  | _ => Enclosure.constant 0

def CompactLowerEBox.tailECAdjusted (b : CompactLowerEBox) (test : NegativeECTest)
    (scale ratioFloor : ℚ) (coeffOnly : Bool) : PackedRationalRectangle :=
  let z := (test.tailPolynomial scale ratioFloor coeffOnly).enclosure b.tailECEnclosures
  z.approx.subtract (scalar z.error)

theorem CompactLowerEBox.tailEC_nonneg {b : CompactLowerEBox} {test : NegativeECTest}
    {scale ratioFloor : ℚ} {coeffOnly : Bool} {bits : ℕ}
    (hA : b.a₀ < b.a₁) (hM : b.m₀ < b.m₁)
    (hPacked : PackedSign (b.tailECAdjusted test scale ratioFloor coeffOnly) bits)
    {x m : ℝ} (hx : x ∈ Icc (b.a₀ : ℝ) (b.a₁ : ℝ))
    (hm : m ∈ Icc (b.m₀ : ℝ) (b.m₁ : ℝ)) :
    let δ := if b.highDeficit then 28/25 else (2-m)/3
    0 ≤ if coeffOnly then test.tailRatioCoefficient scale m δ x else
      (ratioFloor : ℝ)*test.tailRatioCoefficient scale m δ x+m*test.tailConstant m δ x := by
  let δ (t : ℝ) := if b.highDeficit then (28/25 : ℝ) else (2-t)/3
  change 0 ≤ if coeffOnly then test.tailRatioCoefficient scale m (δ m) x else _
  rw [← test.tailPolynomial_value]
  apply Enclosure.nonneg_on_closed_rectangle
    (e := (test.tailPolynomial scale ratioFloor coeffOnly).enclosure b.tailECEnclosures)
    (by exact_mod_cast hA) (by exact_mod_cast hM) _ _ hPacked hx hm
  · apply CertificatePolynomial.continuous_realValue
    intro i
    cases i <;> simp only [tailECInputs]
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · unfold δ
      split <;> fun_prop
  · intro X Y hX hY
    apply CertificatePolynomial.enclosure_validAt _ hX hY zero_le_one le_rfl
    intro i
    cases i
    · exact b.argument_valid hX hY
    · exact b.mean_valid hX hY
    · simpa only [tailECEnclosures,tailECInputs,Rat.cast_zero] using Enclosure.constant_validAt 0 1 X Y
    · simpa only [tailECEnclosures,tailECInputs,Rat.cast_zero] using Enclosure.constant_validAt 0 1 X Y
    · exact b.deficit_valid hX hY

theorem NegativeECTest.tail_nonneg_of_deficit_endpoints (test : NegativeECTest)
    (scale ratioFloor : ℚ) (coeffOnly : Bool) {x m δ : ℝ}
    (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hlo : let z := (2-m)/3
      0 ≤ if coeffOnly then test.tailRatioCoefficient scale m z x else
        (ratioFloor : ℝ)*test.tailRatioCoefficient scale m z x+m*test.tailConstant m z x)
    (hhi : let z := (28/25 : ℝ)
      0 ≤ if coeffOnly then test.tailRatioCoefficient scale m z x else
        (ratioFloor : ℝ)*test.tailRatioCoefficient scale m z x+m*test.tailConstant m z x) :
    0 ≤ if coeffOnly then test.tailRatioCoefficient scale m δ x else
      (ratioFloor : ℝ)*test.tailRatioCoefficient scale m δ x+m*test.tailConstant m δ x := by
  let F (t : ℝ) := if coeffOnly then test.tailRatioCoefficient scale m t x else
    (ratioFloor : ℝ)*test.tailRatioCoefficient scale m t x+m*test.tailConstant m t x
  change 0 ≤ F δ
  apply nonneg_of_concave_interval_endpoints (F := F) _ hδ hlo hhi
  refine ⟨convex_Icc _ _, ?_⟩
  intro a _ b _ v w _ _ hvw
  have hF (z : ℝ) : F z = (F 1-F 0)*z+F 0 := by
    cases test <;> cases coeffOnly <;>
      simp only [F,tailRatioCoefficient,tailConstant,lowerEBound,upperEBound,
        Bool.false_eq_true,ite_false,ite_true] <;> ring
  have h : F (v • a+w • b) = v • F a+w • F b := by
    rw [hF (v • a+w • b),hF a,hF b]
    simp only [smul_eq_mul]
    linear_combination -F 0*hvw
  exact h.ge

end Chord.AnalyticKernel

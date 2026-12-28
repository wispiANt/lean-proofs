module

public import Chord.PackedCompactCurvature
public import Chord.PackedCompactLowerEBoxData
public import Chord.CertificatePolynomialContinuity
public import Chord.PackedRectangleClosedEnclosure
public import Chord.LowerEOriginIdentify
public import Chord.ChordNegativeCurvatureTerms

@[expose] public section

/-! End-to-end compact negative curvature certificates in the first
mean band. Both tests use the same Taylor enclosures as lower E. -/

open Set
open Chord.Packing Chord.Packing.PackedRationalRectangle

namespace Chord.AnalyticKernel

abbrev PackedCompactCurvatureBoxP := CertificatePolynomial CompactLowerEInput

def compactCurvaturePolynomial (second : Bool) : CertificatePolynomial CompactCurvatureInput :=
  if second then compactCurvatureSecondPolynomial else compactCurvatureFirstPolynomial

theorem CompactLowerEBox.certify_compact_model {ι : Type} {b : CompactLowerEBox} (hb : b.Valid)
    (p : CertificatePolynomial ι) (model : ι → PackedCompactCurvatureBoxP) {bits : ℕ}
    (hPacked : let e := p.enclosure (fun i => (model i).enclosure b.inputs)
      PackedSign (e.approx.subtract (scalar e.error)) bits)
    {x y : ℝ} (hx : x ∈ Icc (b.a₀ : ℝ) (b.a₁ : ℝ))
    (hy : y ∈ Icc (b.m₀ : ℝ) (b.m₁ : ℝ)) :
    let z : ℝ := if b.highDeficit then 28/25 else (2-y)/3
    0 ≤ p.realValue
      (fun i => (model i).realValue (compactLowerENegativeInputs x y z)) := by
  let z (y : ℝ) : ℝ := if b.highDeficit then 28/25 else (2-y)/3
  change 0 ≤ p.realValue
    (fun i => (model i).realValue (compactLowerENegativeInputs x y (z y)))
  apply Enclosure.nonneg_on_closed_rectangle (e := p.enclosure (fun i => (model i).enclosure b.inputs))
    (by exact_mod_cast hb.argumentOrder) (by exact_mod_cast hb.meanOrder) _ _ hPacked hx hy
  · apply CertificatePolynomial.continuous_realValue
    intro i
    apply CertificatePolynomial.continuous_realValue
    intro j
    cases j <;> simp only [compactLowerENegativeInputs]
    · fun_prop
    · fun_prop
    · fun_prop
    · exact (continuous_dampedMoment 0).comp (by fun_prop)
    · unfold z
      split <;> fun_prop
  · intro X Z hX hZ
    apply CertificatePolynomial.enclosure_validAt p hX hZ zero_le_one le_rfl
    intro i
    apply CertificatePolynomial.enclosure_validAt (model i) hX hZ zero_le_one le_rfl
    intro j
    cases j
    · exact b.argument_valid hX hZ
    · exact b.mean_valid hX hZ
    · exact b.exp_valid hb hX hZ
    · exact b.moment_valid hb hX hZ
    · exact b.deficit_valid hX hZ

end Chord.AnalyticKernel

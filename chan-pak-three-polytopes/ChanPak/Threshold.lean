module

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

public import PaperLib.Computability.CountingComplexity.ParsimoniousCookLevin
public import PaperLib.Computability.CountingComplexity.Toda

import all PaperLib.Computability.CountingComplexity.Basic
import all PaperLib.Computability.CountingComplexity.OracleClasses

import all PaperLib.Computability.Complexity.KarpReduction.Basic

@[expose] public section


/-!
PP in PaperLib is the nonnegative locus of a difference of two #P functions.
Apply parsimonious Cook–Levin twice, so that the comparison is between two
counts of perfect three-dimensional matchings. Only covering instances of
positive order are queried. The oracle may behave arbitrarily off this promise.
-/
open Computability Turing
namespace ChanPak

theorem thresholdReduction {D : Set (ThreeDMHypergraph × ThreeDMHypergraph)}
    (correct : ∀ X Y : ThreeDMHypergraph, 1 ≤ X.k → X.Covers → 1 ≤ Y.k → Y.Covers →
      ((X,Y) ∈ D ↔ countThreeDM Y ≤ countThreeDM X))
    {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InPP ea L) :
    PolyTimeManyOneReducible ea (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph)
      L D := by
  obtain ⟨g, ⟨a,b,ha,hb,hg⟩,h⟩ := hL
  obtain ⟨r,hr,hrk,hrc,hra⟩ := inSharpP_parsimoniousReducible_covering_threeDM ha
  obtain ⟨s,hs,hsk,hsc,hsb⟩ := inSharpP_parsimoniousReducible_covering_threeDM hb
  refine ⟨fun x => (r x,s x), hr.prodMk hs, ?_⟩
  intro x
  rw [h, hg, hra, hsb, correct _ _ (hrk x) (hrc x) (hsk x) (hsc x)]
  omega

theorem thresholdCollapse {k : ℕ} {D : Set (ThreeDMHypergraph × ThreeDMHypergraph)}
    (hD : InSigmaP (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph) k D)
    (correct : ∀ X Y : ThreeDMHypergraph, 1 ≤ X.k → X.Covers → 1 ≤ Y.k → Y.Covers →
      ((X,Y) ∈ D ↔ countThreeDM Y ≤ countThreeDM X))
    {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InPH ea L) :
    InSigmaP ea (k+1) L := by
  obtain ⟨A,hA,hO⟩ := inPH_inPOracleClass_PP hL
  exact ⟨A, inSigmaP_of_manyOneReducible (thresholdReduction correct hA) hD, hO.inNPOracle⟩

end ChanPak

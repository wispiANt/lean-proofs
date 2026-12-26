module

public import ChanPak.Oracle
public import ChanPak.Comparison
public import ChanPak.Deletion
public import ChanPak.CountingRuntime
public import ChanPak.CountingSharp
public import ChanPak.Threshold

import all PaperLib.Computability.CountingComplexity.OracleClasses

@[expose] public section


/-! Chan–Pak §10.8. All inputs used in the reduction have even dimension,
two full-dimensional bodies, and one repeated body of codimension one.
The language may answer arbitrarily on strings outside the promise. -/
open Computability
namespace ChanPak
open Wire Counting

def Collapses : Prop :=
  ∃ j : ℕ, ∀ {α Γ : Type} {ea : α → List Γ} {L : Set α},
    InPH ea L ↔ InSigmaP ea j L

/-- The conclusion holds for every fixed serialization of the finite alphabet. -/
theorem three_polytope_hardness {c : Dst → List Bool} {A : Set (List Bool)}
    (correct : DecidesBits c A) (algorithm : InPH id A) : Collapses := by
  have le : EasyLE := easyLE_of_easyRatio (easy_ratio correct algorithm)
  have recov : EasyRecovery := by
    intro α Γ _ ea k n L f hk hn hL hf
    exact recover_poly hk hn hL hf
  obtain ⟨k,hk⟩ := comparisonPH le recov
  refine ⟨k+1,?_⟩
  intro α Γ ea L
  exact ⟨thresholdCollapse (inSigmaP_iff_inSigmaPAlt.mpr hk)
    (fun _ _ _ _ _ _ => Iff.rfl),fun h => ⟨_,h⟩⟩

theorem three_polytope_not_in_PH (hc : ¬ Collapses) {c : Dst → List Bool}
    {A : Set (List Bool)} (h : DecidesBits c A) : ¬ InPH id A :=
  fun g => hc (three_polytope_hardness h g)

end ChanPak

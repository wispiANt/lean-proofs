module

public import EH26.ExtractCounts
public import EH26.ExtractRecorded

/-! End-to-end extraction from finite first-register experiments. -/

@[expose] public section
namespace EH26.Extract
open EH25.Opt Geo.Words.Game

/-- Average estimates over the first register. The second estimate
uses only the expected *mass* deleted, including wholly discarded trees. -/
structure Experiment (k n m d p : Nat) (ε : Rat) where
  X : Type
  law : Erdos838.Extraction.Law X
  atClass : X → Register k n m d ε
  slots : 2 * law.mean (fun x => (atClass x).variation) ≤ ε
  pruning : 2 * penalty p * law.mean (fun x =>
    (atClass x).P.c.law.mean (atClass x).history.removed) ≤ tol k

variable {k n m d p : Nat} {ε : Rat}

theorem Experiment.pick (E : Experiment k n m d p ε) (hk : 8 ≤ k) (pe : 0 < ε) :
    ∃ x, (E.atClass x).variation ≤ ε ∧ (E.atClass x).history.risk p ≤ tol k := by
  let v := fun x => (E.atClass x).variation
  let r := fun x => (E.atClass x).history.risk p
  have a : 2 * E.law.mean v ≤ ε := E.slots
  have b : 2 * E.law.mean r ≤ tol k := by
    unfold r History.risk
    rw [E.law.scale,← Rat.mul_assoc]
    exact E.pruning
  obtain ⟨x,h⟩ := E.law.pick (fun y => tol k * v y + ε * r y)
  rw [E.law.add,E.law.scale,E.law.scale] at h
  have pt := tol_pos hk
  have c := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt pt)
  have e := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt pe)
  have i := Rat.mul_nonneg (Rat.le_of_lt pt) (show 0 ≤ v x from (E.atClass x).nn)
  have j := Rat.mul_nonneg (Rat.le_of_lt pe) (show 0 ≤ r x from (E.atClass x).history.risk_nn p)
  refine ⟨x,?_,?_⟩
  · change v x ≤ ε
    apply Rat.le_of_mul_le_mul_left _ pt
    grind
  · change r x ≤ tol k
    apply Rat.le_of_mul_le_mul_left _ pe
    grind

end EH26.Extract

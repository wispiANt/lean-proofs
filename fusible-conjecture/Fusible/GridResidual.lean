module

public import Fusible.GridPrice
public import Fusible.FusibleReduction

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- A finite reference prefix, ending in a cell above the operand whose
precision resolves the operand. Every preceding step is in a real strip. -/
def GridCheckpoint (r F : ℚ) : Prop :=
  ∃ a y m, (∀ i < a, 1 ≤ T^[i] r) ∧ IsFusible y ∧ T^[a] r = cellR y m ∧
    F ≤ cellR y m ∧ EnxLimit.Grid F (hmax y+m+1)

private theorem prefix_price {P r : ℚ} (ih : IH P) (fr : IsFusible r) (rp : r < P) (a : ℕ)
    (realSteps : ∀ i < a, 1 ≤ T^[i] r) :
    IsFusible (T^[a] r) ∧ T^[a] r < P ∧ hmax r = a + hmax (T^[a] r) := by
  induction a with
  | zero => exact ⟨fr,rp,by simp⟩
  | succ a rec =>
    obtain ⟨f,p,step⟩ := rec (fun i hi => realSteps i (by omega))
    have real := realSteps a (by omega)
    have price := ih _ f p _ _ _ (strip_spec real)
    change IsFusible (T (T^[a] r)) ∧ hmax (T^[a] r) = hmax (T (T^[a] r))+1 at price
    rw [Function.iterate_succ_apply']
    exact ⟨price.1,(T_lt real).trans p,by have := price.2; omega⟩

/-- A checkpoint anywhere on the reference descent pays the actual scalar
race on an admitted row, at an arbitrary cut. -/
theorem weakRace_of_checkpoint {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (row : InputN C P v F g n) (ih : IH P) (hit : GridCheckpoint (ref P v n) F) :
    WeakRace C (ref P v n) F := by
  obtain ⟨a,y,m,realSteps,fy,eq,le,grid⟩ := hit
  have cr : (1 : ℚ) ≤ C := by linarith [row.band,row.cut.2]
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  have rp : ref P v n < P := (descent_value row.iv).2.2.2.2
  have fp := (row.split.operand (Or.inl rfl)).2
  obtain ⟨-,cp,price⟩ := prefix_price ih fr rp a realSteps
  rw [eq] at cp price
  have f2 : 2 ≤ F := by have h := row.high.1; unfold Z at h; linarith [row.band,gapOf_pos v]
  have cell := (pure_grid_price ih fy m row.split.left f2 le cp grid).1
  obtain ⟨dr,zr,pr⟩ := drop_exists_below_parent cr ih _ fr rp.le
  obtain ⟨df,zf,pf⟩ := drop_exists_below_parent cr ih _ row.split.left fp.le
  have eR := (priceC cr pr ih fr rp).2
  have eF := (priceC cr pf ih row.split.left fp).2
  exact ⟨dr,zr,df,zf,pr,pf,by omega⟩

/-- The original three non-GATE/RUN obligations are needed only when
the reference has no such checkpoint. -/
theorem items_of_uncovered
    (i1 : ∀ C P v F g n, InputN C P v F g n → IH P → F < C →
      ¬ GridCheckpoint (ref P v n) F → RecordAbove (ref P v n) F ∨ WeakRace C (ref P v n) F)
    (i2 : ∀ C P v F g n, InputN C P v F g n → IH P → (C : ℚ) ≤ F → ¬ GateRun C F g →
      CellHit C F → ¬ GridCheckpoint (ref P v n) F → WeakRace C (ref P v n) F)
    (i4 : ∀ C P v F g n, InputN C P v F g n → IH P → (C : ℚ) ≤ F → ¬ GateRun C F g →
      ¬ CellHit C F → ¬ GridCheckpoint (ref P v n) F → WeakRace C (ref P v n) F) :
    Item1 ∧ Item2 ∧ Item4 := by
  refine ⟨?_,?_,?_⟩
  · intro C P v F g n row ih cut
    by_cases hit : GridCheckpoint (ref P v n) F
    · exact Or.inr (weakRace_of_checkpoint row ih hit)
    · exact i1 _ _ _ _ _ _ row ih cut hit
  · intro C P v F g n row ih cut family cell
    by_cases hit : GridCheckpoint (ref P v n) F
    · exact weakRace_of_checkpoint row ih hit
    · exact i2 _ _ _ _ _ _ row ih cut family cell hit
  · intro C P v F g n row ih cut family cell
    by_cases hit : GridCheckpoint (ref P v n) F
    · exact weakRace_of_checkpoint row ih hit
    · exact i4 _ _ _ _ _ _ row ih cut family cell hit

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.weakRace_of_checkpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.items_of_uncovered

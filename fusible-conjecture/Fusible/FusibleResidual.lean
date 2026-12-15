module

public import Fusible.WordCheckpoint

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- The scalar inequality for an admitted row outside the grid, record,
ordered-cell, finite-word and reflected-mate certificates. -/
def UncoveredScalar : Prop := ∀ (C : ℕ) P v F g n, InputN C P v F g n → IH P →
  ¬ GridCheckpoint (ref P v n) F → ¬ RecordAbove (ref P v n) F →
  ¬ OrderedCells C (ref P v n) F → ¬ WordCheckpoint (ref P v n) F →
  ¬ IsFusible (2*ref P v n-1-F) → ¬ IsFusible (2*S (ref P v n)-1-F) →
  hmax F ≤ hmax (ref P v n)

private theorem scalar_of_record {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) (record : RecordAbove (ref P v n) F) : hmax F < hmax (ref P v n) := by
  obtain ⟨j,z,d,steps,den,gain⟩ := record
  have one : 1 ≤ F := by have := row.high.1; unfold Z at this; linarith [row.band,gapOf_pos v]
  have fr := membership row.lim.1 row.iv ih
  have rp := (descent_value row.iv).2.2.2.2
  obtain ⟨fz,e⟩ := price steps one ih fr rp
  have := den _ (Splits.gridF fz le_rfl)
  omega

private theorem scalar_on_rows (rest : UncoveredScalar) {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (row : InputN C P v F g n) (ih : IH P) : hmax F ≤ hmax (ref P v n) := by
  by_cases chk : GridCheckpoint (ref P v n) F
  · exact weak_pays row ih (weakRace_of_checkpoint row ih chk)
  by_cases rec : RecordAbove (ref P v n) F
  · exact (scalar_of_record row ih rec).le
  by_cases matchCell : OrderedCells C (ref P v n) F
  · have c1 : (1:ℚ) ≤ C := by linarith [row.band,row.cut.2]
    exact scalar_of_ordered_cells (by exact_mod_cast c1) ih (membership row.lim.1 row.iv ih)
      (descent_value row.iv).2.2.2.2 row.split.left (row.split.operand (Or.inl rfl)).2 matchCell
  by_cases word : WordCheckpoint (ref P v n) F
  · exact scalar_of_word_checkpoint ih (membership row.lim.1 row.iv ih) (descent_value row.iv).2.2.2.2
      row.split.left (row.split.operand (Or.inl rfl)).2 word
  by_cases refl : IsFusible (2*ref P v n-1-F) ∨ IsFusible (2*S (ref P v n)-1-F)
  · exact scalar_of_reflection row ih refl
  exact rest _ _ _ _ _ _ row ih chk rec matchCell word (fun h => refl (.inl h)) (fun h => refl (.inr h))

private theorem weak_of_scalar {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) (s : hmax F ≤ hmax (ref P v n)) : WeakRace C (ref P v n) F := by
  have cut : (1:ℚ) ≤ C := by linarith [row.band,row.cut.2]
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  have rp : ref P v n < P := (descent_value row.iv).2.2.2.2
  have fp := (row.split.operand (Or.inl rfl)).2
  obtain ⟨a,x,rx⟩ := drop_exists_below_parent cut ih _ fr rp.le
  obtain ⟨b,y,fy⟩ := drop_exists_below_parent cut ih _ row.split.left fp.le
  have er := (priceC cut rx ih fr rp).2
  have ef := (priceC cut fy ih row.split.left fp).2
  exact ⟨a,x,b,y,rx,fy,by omega⟩

/-- The catalog conjecture with one remaining family of uncovered scalar
comparisons. The strict GATE/RUN conclusion follows from the same scalar
bound through the proved grade separation and duration bounds. -/
theorem conj_7_1_of_uncovered (rest : UncoveredScalar) (x y q : ℚ) (n : ℕ)
    (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y-x
    let ℓ (n : ℕ) := y+1-m/2^n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n+1)) → IsFusible (2*q-1-x-(2-1/2^n)*m) := by
  intro m ℓ hq hmem
  have weak {C P v F g n} (row : InputN C P v F g n) (ih : IH P) :=
    weak_of_scalar row ih (scalar_on_rows rest row ih)
  have strong {C P v F g n L K run} (row : GRRow C P v F g n L K run) :=
    race_of_graded (operandTable_of_run operandTableRun_holds) pureMono_holds clockGate_holds clockRun_holds
      row (graded_of_scalar row (scalar_on_rows rest row.input row.ih))
  have i3 : Item3 := by
    intro C P v F g n row ih fc gr
    obtain ⟨L,K,fl,gl,cl,k1,cell⟩ := gr
    rcases cell with hg | hr
    · exact strong (run := false) ⟨row,ih,fc,fl,gl,cl,k1,hg⟩
    · exact strong (run := true) ⟨row,ih,fc,fl,gl,cl,k1,hr⟩
  have iv : InIv x y q n := ⟨fus_x,fus_y,lt,nmem_Ioo,hmem⟩
  exact (IB.conj_7_1_everyband_ib (fun _ _ _ _ _ _ r ih _ => Or.inr (weak r ih))
    (fun _ _ _ _ _ _ r ih _ _ _ => weak r ih) i3 (fun _ _ _ _ _ _ r ih _ _ _ => weak r ih) iv hq).1

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_of_uncovered

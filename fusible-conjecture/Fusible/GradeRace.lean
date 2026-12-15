module

public import Fusible.SeedGrade
public import Fusible.GridResidual

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit)
noncomputable section

private theorem row_scales {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) :
    let q := opIdx C L K run
    2 ≤ q ∧ hmax L ≤ q+1 ∧ hmax (cbase C run)+K ≤ q+1 := by
  have k1 := row.K1
  have lP : L < P := by
    have lp := (row.input.split.operand (Or.inr rfl)).2
    have sl : L < g := by rw [row.gL]; unfold S; linarith [gapOf_pos L]
    exact sl.trans lp
  have c3 := row.C3
  have anc := anchor_height (by omega : 1 ≤ C) row.ih _ row.fusL row.CL lP
  cases run with
  | false =>
    simp only [opIdx,cbase,Bh]
    split_ifs <;> omega
  | true =>
    have hz : hmax (Z ((C:ℚ)-1)) = hmax ((C:ℚ)-1)+1 := hZ_run c3 rfl
    simp only [opIdx,cbase,Bh,hz]
    split_ifs <;> omega

private theorem row_parent_grid {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) : EnxLimit.Grid P (opIdx C L K run+2) := by
  let y := cbase C run
  let q := opIdx C L K run
  obtain ⟨_,a,b⟩ := row_scales row
  change hmax L ≤ q+1 at a
  change hmax y+K ≤ q+1 at b
  have k1 := row.K1
  have fy : IsFusible y := (cbase_bounds row.C3 run).1
  have gy : EnxLimit.Grid y (q+1) := Splits.gridF fy (by omega)
  have s : EnxLimit.Grid (S y) (q+1) := gAdd gy (gPow (hmax y+1) _ (by omega))
  have gcell : EnxLimit.Grid (cellPt y K) (q+1) :=
    gSub (gAdd s (gOne _)) (gPow _ _ b)
  have fusion : (L+cellPt y K+1)/2 = P := by
    have val := row.input.split.value
    have anchor : g = L+gapOf L := row.gL
    have cell : F+gapOf L = cellPt y K := row.cell
    linarith
  exact fusion ▸ gFuse (Splits.gridF row.fusL a) gcell

/-- The reference need only dominate the height of the pure target grade. -/
theorem graded_of_reference_floor {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) (tall : hmax (Dp C (opIdx C L K run)) ≤ hmax (ref P v n)) :
    Graded C P L K run := by
  let q := opIdx C L K run
  have c3 := row.C3
  have c1 : (1:ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have edgeOrGrid : Graded C P L K run ∨ EnxLimit.Grid (ref P v n) (q+2) := by
    by_cases bot : Bottom P
    · obtain ⟨a,b,i,iv,e⟩ := bot
      have ab := (Barrier.spec iv).1
      have be := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
      have cell : P = cellR a i := by rw [e,be]; unfold edge cellR gapOf; ring
      by_cases prec : q ≤ hmax a+i+1
      · exact Or.inl (graded_of_parent_cell row (by rwa [ab]) (by rwa [ab]))
      · right
        have te : T P = ref P v n := T_eq row.input.iv
        rw [← te,cell,T_cellR iv.1]
        have gy : EnxLimit.Grid a (q+2) := Splits.gridF iv.1 (by omega)
        have div : gapOf a/2^i = bit (hmax a+i+1) := by unfold gapOf bit; ring
        rw [div]
        exact gSub (gAdd gy (gOne _)) (gPow _ _ (by omega))
    · right
      have above : 2 ≤ P := (show (2:ℚ) ≤ C by exact_mod_cast (show 2 ≤ C by omega)).trans row.P_ge
      have g := (StrictProof.stripTick above bot (row_parent_grid row)).2.2.1
      rw [T_eq row.input.iv] at g
      exact gUp g (by dsimp [q]; omega)
  rcases edgeOrGrid with done | grid
  · exact done
  obtain ⟨d,j,_,_,_,path,_,_,_,_⟩ := row_pure_landing row
  obtain ⟨e,_,refPath⟩ := dropC_step_inv path row.P_ge
  rw [T_eq row.input.iv] at refPath
  have rP : ref P v n < P := (descent_value row.input.iv).2.2.2.2
  have fr := membership row.input.lim.1 row.input.iv row.ih
  have q2 : 2 ≤ q := (row_scales row).1
  have eq : q-2+2 = q := by omega
  have eqg : q-2+4 = q+2 := by omega
  have grade := pure_grade_of_height (t := q-2) row.ih c3 fr row.P_ge rP
    (eqg.symm ▸ grid) (eq.symm ▸ tall) refPath
  exact ⟨j,d,by change q ≤ j; omega,path⟩

/-- Reaching the operand's scalar price at the reference suffices for the
full operand-table grade at every GATE and RUN index and every cut. -/
theorem graded_of_scalar {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) (scalar : hmax F ≤ hmax (ref P v n)) :
    Graded C P L K run := by
  have c3 := row.C3
  have c1 : (1:ℚ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have fP := (row.input.split.operand (Or.inl rfl)).2
  have operand := (operandTable_of_run operandTableRun_holds) C P v F g n L K run row
  have price := (priceC c1 operand row.ih row.input.split.left fP).2
  apply graded_of_reference_floor row
  omega

/-- A verified checkpoint now pays both coordinates of the strict GATE/RUN
race, including its mandatory strict inequality. -/
theorem strictRace_of_checkpoint {C : ℕ} {P v F g L : ℚ} {n K : ℕ} {run : Bool}
    (row : GRRow C P v F g n L K run) (hit : GridCheckpoint (ref P v n) F) :
    StrictRace C (ref P v n) F := by
  have scalar := weak_pays row.input row.ih (weakRace_of_checkpoint row.input row.ih hit)
  exact race_of_graded (operandTable_of_run operandTableRun_holds) pureMono_holds clockGate_holds
    clockRun_holds row (graded_of_scalar row scalar)

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.graded_of_scalar
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strictRace_of_checkpoint

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.graded_of_reference_floor

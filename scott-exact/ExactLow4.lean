module

public import ExactLow4Data
public import ExactLowCertificate
public import FastPrice

@[expose] public section

namespace TwoColours.Cells.ExactLow4
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384
def costs := mesh.program prog

theorem core : mesh.check = true := by decide +kernel
theorem priced : mesh.priced quote = true := by decide +kernel
theorem rows : mesh.rowsOK prog (pre.frame w 4 4 (2^100)) = true := by decide +kernel
theorem manyOK : accept (Fr.nat 4) costs.cap costs.X costs.Y costs.many = true := by decide +kernel
theorem positiveOK : positive costs.bands 3 3 (2^100) costs.budget = true := by decide +kernel
theorem first : costs.short 1 = true := by decide +kernel
theorem second : costs.short 2 = true := by decide +kernel
theorem startOK : costs.initialTest 1 = true := by decide +kernel
theorem zeroOK : Zero.Tile.check scale a.ref a.initial tiles = true := by decide +kernel
theorem endOK : Zero.Tile.run scale a.ref a.initial a.last (fun _ => 0) 0 0 0 tiles = true := by decide +kernel
theorem grid : plan.check mesh prog = true := by decide +kernel
theorem ceilOK : prog.ceilings mesh = true := by decide +kernel

theorem checked : block.checkLow quote = true := by
  change (((mesh.testsLow prog quote && mesh.initialCheck pre) &&
    mesh.rowsOK prog (pre.frame w 4 4 (2^100))) && plan.check mesh prog) = true
  simp only [Mesh.testsLow,Mesh.costs,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨core,by decide +kernel⟩,by decide +kernel⟩,priced⟩,
    ⟨⟨⟨⟨⟨⟨by decide +kernel,manyOK⟩,positiveOK⟩,first⟩,second⟩,zeroOK⟩,endOK⟩⟩,
    startOK⟩,ceilOK⟩,by decide +kernel⟩,rows⟩,grid⟩

private theorem price0 : strip0.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price1 : strip1.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price2 : strip2.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price3 : strip3.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price4 : strip4.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price5 : strip5.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price6 : strip6.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price7 : strip7.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price8 : strip8.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price9 : strip9.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price10 : strip10.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price11 : strip11.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price12 : strip12.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price13 : strip13.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem price14 : strip14.check 3 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bookOK : atlas.check block.mesh = true := by
  simp only [PriceAtlas.check, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [List.all_eq_true]
  intro i _
  obtain ⟨i, hi⟩ := i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7
  · exact price8
  · exact price9
  · exact price10
  · exact price11
  · exact price12
  · exact price13
  · exact price14

theorem weighted {r : ℕ} (hl : 4 ≤ r) (hu : r ≤ 4) : Weighted r :=
  block.weightedLow (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu
end TwoColours.Cells.ExactLow4

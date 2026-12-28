module

public import Batch122Data
public import FastPrice

@[expose] public section

namespace TwoColours.Cells.Batch122
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384
def costs := mesh.program prog

theorem core : mesh.check = true := by decide +kernel
theorem priced : mesh.priced quote = true := by decide +kernel
theorem rows : mesh.rowsOK prog (pre.frame w 122 125 (2^100)) = true := by decide +kernel
theorem manyOK : accept (Fr.nat 125) costs.cap costs.X costs.Y costs.many = true := by decide +kernel
theorem positiveOK : positive costs.bands 121 124 (2^100) costs.budget = true := by decide +kernel
theorem first : costs.short 1 = true := by decide +kernel
theorem second : costs.short 2 = true := by decide +kernel
theorem startOK : costs.initialTest 1 = true := by decide +kernel
theorem zeroOK : Zero.Tile.check scale a.ref a.initial tiles = true := by decide +kernel
theorem endOK : Zero.Tile.run scale a.ref a.initial a.last (fun _ => 0) 0 0 0 tiles = true := by decide +kernel
theorem grid : plan.check mesh prog = true := by decide +kernel
theorem ceilOK : prog.ceilings mesh = true := by decide +kernel

theorem checked : block.check quote = true := by
  change (((mesh.tests prog quote && mesh.initialCheck pre) &&
    mesh.rowsOK prog (pre.frame w 122 125 (2^100))) && plan.check mesh prog) = true
  simp only [Mesh.tests,Mesh.costs,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨core,by decide +kernel⟩,by decide +kernel⟩,priced⟩,
    ⟨⟨⟨⟨⟨⟨by decide +kernel,manyOK⟩,positiveOK⟩,first⟩,second⟩,zeroOK⟩,endOK⟩⟩,
    startOK⟩,ceilOK⟩,by decide +kernel⟩,rows⟩,grid⟩

private theorem last0 : Fast.tree 124 strip0.lower strip0.upper strip0.last = true := by
  decide +kernel
private theorem price0 : strip0.check 124 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) last0
private theorem last1 : Fast.tree 124 strip1.lower strip1.upper strip1.last = true := by
  decide +kernel
private theorem price1 : strip1.check 124 = true :=
  Fast.strip_ok (by decide +kernel) last0 last1
private theorem last2 : Fast.tree 124 strip2.lower strip2.upper strip2.last = true := by
  decide +kernel
private theorem price2 : strip2.check 124 = true :=
  Fast.strip_ok (by decide +kernel) last1 last2
private theorem last3 : Fast.tree 124 strip3.lower strip3.upper strip3.last = true := by
  decide +kernel
private theorem price3 : strip3.check 124 = true :=
  Fast.strip_ok (by decide +kernel) last2 last3
private theorem last4 : Fast.tree 124 strip4.lower strip4.upper strip4.last = true := by
  decide +kernel
private theorem price4 : strip4.check 124 = true :=
  Fast.strip_ok (by decide +kernel) last3 last4
private theorem last5 : Fast.tree 124 strip5.lower strip5.upper strip5.last = true := by
  decide +kernel
private theorem price5 : strip5.check 124 = true :=
  Fast.strip_ok (by decide +kernel) last4 last5
private theorem last6 : Fast.tree 124 strip6.lower strip6.upper strip6.last = true := by
  decide +kernel
private theorem price6 : strip6.check 124 = true :=
  Fast.strip_ok (by decide +kernel) last5 last6
private theorem price7 : strip7.check 124 = true :=
  Fast.strip_ok (by decide +kernel) last6 (by decide +kernel)

theorem bookOK : atlas.check block.mesh = true := by
  simp only [PriceAtlas.check, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [List.all_eq_true]
  intro i _
  obtain ⟨i, hi⟩ := i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7

end TwoColours.Cells.Batch122

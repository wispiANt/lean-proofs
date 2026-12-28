module

public import Batch94Data

@[expose] public section

namespace TwoColours.Cells.Batch94
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384
def costs := mesh.program prog

theorem core : mesh.check = true := by decide +kernel
theorem priced : mesh.priced quote = true := by decide +kernel
theorem rows : mesh.rowsOK prog (pre.frame w 94 95 (2^100)) = true := by decide +kernel
theorem manyOK : accept (Fr.nat 95) costs.cap costs.X costs.Y costs.many = true := by decide +kernel
theorem positiveOK : positive costs.bands 93 94 (2^100) costs.budget = true := by decide +kernel
theorem first : costs.short 1 = true := by decide +kernel
theorem second : costs.short 2 = true := by decide +kernel
theorem startOK : costs.initialTest 1 = true := by decide +kernel
theorem zeroOK : Zero.Tile.check scale a.ref a.initial tiles = true := by decide +kernel
theorem endOK : Zero.Tile.run scale a.ref a.initial a.last (fun _ => 0) 0 0 0 tiles = true := by decide +kernel
theorem grid : plan.check mesh prog = true := by decide +kernel
theorem ceilOK : prog.ceilings mesh = true := by decide +kernel

theorem checked : block.check quote = true := by
  change (((mesh.tests prog quote && mesh.initialCheck pre) &&
    mesh.rowsOK prog (pre.frame w 94 95 (2^100))) && plan.check mesh prog) = true
  simp only [Mesh.tests,Mesh.costs,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨core,by decide +kernel⟩,by decide +kernel⟩,priced⟩,
    ⟨⟨⟨⟨⟨⟨by decide +kernel,manyOK⟩,positiveOK⟩,first⟩,second⟩,zeroOK⟩,endOK⟩⟩,
    startOK⟩,ceilOK⟩,by decide +kernel⟩,rows⟩,grid⟩

theorem bookOK : atlas.check block.mesh = true := by decide +kernel

end TwoColours.Cells.Batch94

module

public import OrdinaryDiversity.GrowthTree0
public import OrdinaryDiversity.GrowthTree1
public import OrdinaryDiversity.GrowthTree2
public import OrdinaryDiversity.GrowthTree3

@[expose] public section

namespace FranklWang.Barrier
open Tree (leaf fork)
local notation "L" => leaf
local notation "F" => fork
set_option maxHeartbeats 80000000

theorem start0 : verify (start 0)
    L
    ⟨0,0,0,5000000000⟩ = true := by decide +kernel

theorem start1 : verify (start 1)
    (F L L)
    ⟨0,0,0,5000000000⟩ = true := by decide +kernel

theorem start2 : verify (start 2)
    (F L L)
    ⟨0,0,0,5000000000⟩ = true := by decide +kernel

theorem start3 : verify (start 3)
    (F (F L L) L)
    ⟨0,0,0,5000000000⟩ = true := by decide +kernel

theorem finish0 : verify (finish 0)
    L
    ⟨0,1000000000000,0,5000000000⟩ = true := by decide +kernel

theorem finish1 : verify (finish 1)
    L
    ⟨0,1000000000000,0,5000000000⟩ = true := by decide +kernel

theorem finish2 : verify (finish 2)
    (F L L)
    ⟨0,1000000000000,0,5000000000⟩ = true := by decide +kernel

theorem finish3 : verify (finish 3)
    (F (F L (F L L)) (F (F L L) (F L L)))
    ⟨0,1000000000000,0,5000000000⟩ = true := by decide +kernel

theorem finish4 : verify (finish 4)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨0,1000000000000,0,5000000000⟩ = true := by decide +kernel

theorem finish5 : verify (finish 5)
    (F (F L L) (F L (F L L)))
    ⟨0,1000000000000,0,5000000000⟩ = true := by decide +kernel

theorem finish6 : verify (finish 6)
    L
    ⟨0,1000000000000,0,5000000000⟩ = true := by decide +kernel

end FranklWang.Barrier

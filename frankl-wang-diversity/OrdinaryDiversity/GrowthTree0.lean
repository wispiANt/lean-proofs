module

public import OrdinaryDiversity.Barrier

@[expose] public section

namespace FranklWang.Barrier
open Tree (leaf fork)
local notation "L" => leaf
local notation "F" => fork
set_option maxHeartbeats 80000000

private theorem growth0_0part0 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨425000000000,429687500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part1 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨429687500000,434375000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part2 : verify (growth 0 0)
    (F (F L L) (F L L))
    ⟨425000000000,434375000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth0_0part3 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨434375000000,439062500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part4 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨439062500000,443750000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part5 : verify (growth 0 0)
    (F (F L L) (F L L))
    ⟨434375000000,443750000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth0_0part6 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨443750000000,448437500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part7 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨448437500000,453125000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part8 : verify (growth 0 0)
    (F (F L L) (F L L))
    ⟨443750000000,453125000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth0_0part9 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨453125000000,457812500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part10 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨457812500000,462500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part11 : verify (growth 0 0)
    (F (F L L) (F L L))
    ⟨453125000000,462500000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth0_0part12 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨462500000000,467187500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part13 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨467187500000,471875000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part14 : verify (growth 0 0)
    (F (F L L) L)
    ⟨462500000000,471875000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth0_0part15 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨471875000000,476562500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part16 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨476562500000,481250000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part17 : verify (growth 0 0)
    (F L L)
    ⟨471875000000,481250000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth0_0part18 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨481250000000,485937500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part19 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨485937500000,490625000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part20 : verify (growth 0 0)
    (F L L)
    ⟨481250000000,490625000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth0_0part21 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨490625000000,495312500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part22 : verify (growth 0 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨495312500000,500000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth0_0part23 : verify (growth 0 0)
    (F L L)
    ⟨490625000000,500000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem growth0_0 : verify (growth 0 0)
    (F (F (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L)))) (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))))) (F (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) L)) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F L L))) (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F L L)) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F L L)))))
    ⟨425000000000,500000000000,0,5000000000⟩ = true :=
  (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth0_0part0 growth0_0part1) growth0_0part2) (joinBoxes (joinBoxes growth0_0part3 growth0_0part4) growth0_0part5)) (joinBoxes (joinBoxes (joinBoxes growth0_0part6 growth0_0part7) growth0_0part8) (joinBoxes (joinBoxes growth0_0part9 growth0_0part10) growth0_0part11))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth0_0part12 growth0_0part13) growth0_0part14) (joinBoxes (joinBoxes growth0_0part15 growth0_0part16) growth0_0part17)) (joinBoxes (joinBoxes (joinBoxes growth0_0part18 growth0_0part19) growth0_0part20) (joinBoxes (joinBoxes growth0_0part21 growth0_0part22) growth0_0part23))))

private theorem growth1_0part0 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨430000000000,434375000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part1 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨434375000000,438750000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part2 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨430000000000,438750000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth1_0part3 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨438750000000,443125000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part4 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨443125000000,447500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part5 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨438750000000,447500000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth1_0part6 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨447500000000,451875000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part7 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨451875000000,456250000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part8 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨447500000000,456250000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth1_0part9 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨456250000000,460625000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part10 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨460625000000,465000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part11 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨456250000000,465000000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth1_0part12 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨465000000000,469375000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part13 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨469375000000,473750000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part14 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨465000000000,473750000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth1_0part15 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨473750000000,478125000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part16 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨478125000000,482500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part17 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨473750000000,482500000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth1_0part18 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨482500000000,486875000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part19 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨486875000000,491250000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part20 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨482500000000,491250000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth1_0part21 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨491250000000,495625000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part22 : verify (growth 1 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨495625000000,500000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth1_0part23 : verify (growth 1 0)
    (F (F L L) (F L L))
    ⟨491250000000,500000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem growth1_0 : verify (growth 1 0)
    (F (F (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L)))) (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))))) (F (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L)))) (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))))))
    ⟨430000000000,500000000000,0,5000000000⟩ = true :=
  (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth1_0part0 growth1_0part1) growth1_0part2) (joinBoxes (joinBoxes growth1_0part3 growth1_0part4) growth1_0part5)) (joinBoxes (joinBoxes (joinBoxes growth1_0part6 growth1_0part7) growth1_0part8) (joinBoxes (joinBoxes growth1_0part9 growth1_0part10) growth1_0part11))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth1_0part12 growth1_0part13) growth1_0part14) (joinBoxes (joinBoxes growth1_0part15 growth1_0part16) growth1_0part17)) (joinBoxes (joinBoxes (joinBoxes growth1_0part18 growth1_0part19) growth1_0part20) (joinBoxes (joinBoxes growth1_0part21 growth1_0part22) growth1_0part23))))

private theorem growth2_0part0 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨435000000000,439062500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part1 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨439062500000,443125000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part2 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨435000000000,443125000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth2_0part3 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨443125000000,447187500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part4 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨447187500000,451250000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part5 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨443125000000,451250000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth2_0part6 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨451250000000,455312500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part7 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨455312500000,459375000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part8 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨451250000000,459375000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth2_0part9 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨459375000000,463437500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part10 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨463437500000,467500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part11 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨459375000000,467500000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth2_0part12 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨467500000000,471562500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part13 : verify (growth 2 0)
    (F (F (F (F L L) L) (F L L)) (F L L))
    ⟨471562500000,475625000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part14 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨467500000000,475625000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth2_0part15 : verify (growth 2 0)
    (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L)))
    ⟨475625000000,483750000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part16 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨475625000000,483750000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth2_0part17 : verify (growth 2 0)
    (F (F (F L L) (F L L)) (F L L))
    ⟨483750000000,487812500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part18 : verify (growth 2 0)
    (F (F (F L L) (F (F L L) L)) (F L L))
    ⟨487812500000,491875000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part19 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨483750000000,491875000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth2_0part20 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨491875000000,495937500000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part21 : verify (growth 2 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨495937500000,500000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth2_0part22 : verify (growth 2 0)
    (F (F L L) (F L L))
    ⟨491875000000,500000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem growth2_0 : verify (growth 2 0)
    (F (F (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L)))) (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))))) (F (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F L L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F L L) (F L L))))))
    ⟨435000000000,500000000000,0,5000000000⟩ = true :=
  (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth2_0part0 growth2_0part1) growth2_0part2) (joinBoxes (joinBoxes growth2_0part3 growth2_0part4) growth2_0part5)) (joinBoxes (joinBoxes (joinBoxes growth2_0part6 growth2_0part7) growth2_0part8) (joinBoxes (joinBoxes growth2_0part9 growth2_0part10) growth2_0part11))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth2_0part12 growth2_0part13) growth2_0part14) (joinBoxes growth2_0part15 growth2_0part16)) (joinBoxes (joinBoxes (joinBoxes growth2_0part17 growth2_0part18) growth2_0part19) (joinBoxes (joinBoxes growth2_0part20 growth2_0part21) growth2_0part22))))

private theorem growth3_0part0 : verify (growth 3 0)
    (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L)))
    ⟨440000000000,447500000000,0,1250000000⟩ = true := by decide +kernel

private theorem growth3_0part1 : verify (growth 3 0)
    (F (F L L) (F L L))
    ⟨440000000000,447500000000,1250000000,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part2 : verify (growth 3 0)
    (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L)))
    ⟨447500000000,455000000000,0,1250000000⟩ = true := by decide +kernel

private theorem growth3_0part3 : verify (growth 3 0)
    (F (F L L) (F L L))
    ⟨447500000000,455000000000,1250000000,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part4 : verify (growth 3 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨440000000000,455000000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth3_0part5 : verify (growth 3 0)
    (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L)))
    ⟨455000000000,462500000000,0,1250000000⟩ = true := by decide +kernel

private theorem growth3_0part6 : verify (growth 3 0)
    (F (F L L) (F L L))
    ⟨455000000000,462500000000,1250000000,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part7 : verify (growth 3 0)
    (F (F (F (F L L) L) (F L L)) (F (F L L) (F L L)))
    ⟨462500000000,470000000000,0,1250000000⟩ = true := by decide +kernel

private theorem growth3_0part8 : verify (growth 3 0)
    (F (F L L) (F L L))
    ⟨462500000000,470000000000,1250000000,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part9 : verify (growth 3 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨455000000000,470000000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth3_0part10 : verify (growth 3 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨470000000000,477500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part11 : verify (growth 3 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨477500000000,485000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part12 : verify (growth 3 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨470000000000,485000000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth3_0part13 : verify (growth 3 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨485000000000,492500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part14 : verify (growth 3 0)
    (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L)))
    ⟨492500000000,500000000000,0,1250000000⟩ = true := by decide +kernel

private theorem growth3_0part15 : verify (growth 3 0)
    (F (F L L) (F L L))
    ⟨492500000000,500000000000,1250000000,2500000000⟩ = true := by decide +kernel

private theorem growth3_0part16 : verify (growth 3 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨485000000000,500000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem growth3_0 : verify (growth 3 0)
    (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F L L) L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))
    ⟨440000000000,500000000000,0,5000000000⟩ = true :=
  (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth3_0part0 growth3_0part1) (joinBoxes growth3_0part2 growth3_0part3)) growth3_0part4) (joinBoxes (joinBoxes (joinBoxes growth3_0part5 growth3_0part6) (joinBoxes growth3_0part7 growth3_0part8)) growth3_0part9)) (joinBoxes (joinBoxes (joinBoxes growth3_0part10 growth3_0part11) growth3_0part12) (joinBoxes (joinBoxes growth3_0part13 (joinBoxes growth3_0part14 growth3_0part15)) growth3_0part16)))

private theorem growth4_0part0 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨445000000000,451875000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part1 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨451875000000,458750000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part2 : verify (growth 4 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨445000000000,458750000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth4_0part3 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨458750000000,465625000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part4 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨465625000000,472500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part5 : verify (growth 4 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨458750000000,472500000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth4_0part6 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))
    ⟨472500000000,479375000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part7 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L))
    ⟨479375000000,486250000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part8 : verify (growth 4 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨472500000000,486250000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth4_0part9 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L))
    ⟨486250000000,493125000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part10 : verify (growth 4 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L (F L L)))
    ⟨493125000000,500000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth4_0part11 : verify (growth 4 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨486250000000,500000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem growth4_0 : verify (growth 4 0)
    (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L)) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))
    ⟨445000000000,500000000000,0,5000000000⟩ = true :=
  (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth4_0part0 growth4_0part1) growth4_0part2) (joinBoxes (joinBoxes growth4_0part3 growth4_0part4) growth4_0part5)) (joinBoxes (joinBoxes (joinBoxes growth4_0part6 growth4_0part7) growth4_0part8) (joinBoxes (joinBoxes growth4_0part9 growth4_0part10) growth4_0part11)))

private theorem growth5_0part0 : verify (growth 5 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L))
    ⟨450000000000,456250000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part1 : verify (growth 5 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L))
    ⟨456250000000,462500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part2 : verify (growth 5 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨450000000000,462500000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth5_0part3 : verify (growth 5 0)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L))
    ⟨462500000000,468750000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part4 : verify (growth 5 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨468750000000,475000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part5 : verify (growth 5 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨462500000000,475000000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth5_0part6 : verify (growth 5 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨475000000000,481250000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part7 : verify (growth 5 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨481250000000,487500000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part8 : verify (growth 5 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨475000000000,487500000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem growth5_0part9 : verify (growth 5 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨487500000000,493750000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part10 : verify (growth 5 0)
    (F (F (F (F L L) L) (F (F L L) L)) (F L L))
    ⟨493750000000,500000000000,0,2500000000⟩ = true := by decide +kernel

private theorem growth5_0part11 : verify (growth 5 0)
    (F (F (F L L) (F L L)) (F (F L L) (F L L)))
    ⟨487500000000,500000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem growth5_0 : verify (growth 5 0)
    (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L)) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))
    ⟨450000000000,500000000000,0,5000000000⟩ = true :=
  (joinBoxes (joinBoxes (joinBoxes (joinBoxes growth5_0part0 growth5_0part1) growth5_0part2) (joinBoxes (joinBoxes growth5_0part3 growth5_0part4) growth5_0part5)) (joinBoxes (joinBoxes (joinBoxes growth5_0part6 growth5_0part7) growth5_0part8) (joinBoxes (joinBoxes growth5_0part9 growth5_0part10) growth5_0part11)))

end FranklWang.Barrier

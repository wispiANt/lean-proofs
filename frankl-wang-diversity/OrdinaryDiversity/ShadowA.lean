module

public import OrdinaryDiversity.Barrier

@[expose] public section

namespace FranklWang.Barrier
open Tree (leaf fork)
local notation "L" => leaf
local notation "F" => fork
set_option maxHeartbeats 80000000


private theorem chunk1 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L L)))))
    ⟨246250000000,254179687500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk2 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L))))))
    ⟨254179687500,262109375000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk3 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨262109375000,270039062500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk4 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))
    ⟨262109375000,270039062500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk5 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨270039062500,277968750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk6 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))
    ⟨270039062500,277968750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk7 : verify (shadow 7)
    (F (F (F (F L L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))))
    ⟨277968750000,285898437500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk8 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))
    ⟨277968750000,285898437500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk9 : verify (shadow 7)
    (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))))
    ⟨285898437500,293828125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk10 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))
    ⟨285898437500,293828125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk11 : verify (shadow 7)
    (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))))
    ⟨293828125000,301757812500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk12 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))
    ⟨293828125000,301757812500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk13 : verify (shadow 7)
    (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))))
    ⟨301757812500,309687500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk14 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨301757812500,309687500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk15 : verify (shadow 7)
    (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))))
    ⟨309687500000,317617187500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk16 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨309687500000,317617187500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk17 : verify (shadow 7)
    (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) (F L L))) (F (F L L) (F L L))))
    ⟨317617187500,325546875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk18 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨317617187500,325546875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk19 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))))
    ⟨325546875000,333476562500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk20 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨325546875000,333476562500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk21 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F (F L L) L))))
    ⟨333476562500,341406250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk22 : verify (shadow 7)
    (F (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨333476562500,341406250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk23 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨341406250000,349335937500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk24 : verify (shadow 7)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨341406250000,349335937500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk25 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨349335937500,357265625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk26 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨349335937500,357265625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk27 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨357265625000,365195312500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk28 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨357265625000,365195312500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk29 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨365195312500,373125000000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk30 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨365195312500,373125000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk31 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨373125000000,381054687500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk32 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨373125000000,381054687500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk33 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨381054687500,388984375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk34 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨381054687500,388984375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk35 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L (F L L)))))
    ⟨388984375000,396914062500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk36 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨388984375000,396914062500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk37 : verify (shadow 7)
    (F (F (F (F (F L L) L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨396914062500,404843750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk38 : verify (shadow 7)
    (F (F (F (F (F L L) (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨396914062500,404843750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk39 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨404843750000,412773437500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk40 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))
    ⟨404843750000,412773437500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk41 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L))))
    ⟨412773437500,420703125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk42 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L))))
    ⟨412773437500,420703125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk43 : verify (shadow 7)
    (F (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L))))))
    ⟨420703125000,428632812500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk44 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L L) (F L L))))))
    ⟨428632812500,436562500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk45 : verify (shadow 7)
    (F (F (F L L) (F L L)) (F (F L L) (F L (F L L))))
    ⟨436562500000,444492187500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk46 : verify (shadow 7)
    (F (F (F (F L L) (F L L)) (F (F (F L L) (F L (F L L))) (F (F L L) (F (F L L) (F L L))))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L)))))
    ⟨436562500000,444492187500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk47 : verify (shadow 7)
    (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L (F L L)))))
    ⟨444492187500,452421875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk48 : verify (shadow 7)
    (F (F (F (F L (F L L)) (F (F L L) (F (F L L) (F L L)))) (F (F (F (F L L) L) L) (F (F L L) L))) (F (F (F (F L L) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) L)))
    ⟨444492187500,452421875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk49 : verify (shadow 7)
    (F (F (F L (F L L)) (F (F L (F L L)) (F (F L L) (F (F L L) (F L L))))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L)))))
    ⟨452421875000,460351562500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk50 : verify (shadow 7)
    (F (F (F (F (F (F L L) L) L) (F (F L L) L)) (F L L)) (F (F (F L L) L) L))
    ⟨452421875000,460351562500,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk51 : verify (shadow 7)
    (F (F (F L (F L (F L L))) (F (F L L) (F (F L L) (F L L)))) (F (F (F (F L L) L) L) (F (F L L) L)))
    ⟨460351562500,464316406250,0,2500000000⟩ = true := by decide +kernel

private theorem chunk52 : verify (shadow 7)
    (F (F (F (F L (F L (F L L))) (F (F L L) L)) (F (F (F L L) (F (F L L) L)) (F L L))) (F (F L L) L))
    ⟨464316406250,468281250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk53 : verify (shadow 7)
    (F (F (F L L) L) (F L L))
    ⟨460351562500,468281250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk54 : verify (shadow 7)
    (F (F (F (F (F (F (F (F L L) L) L) (F L L)) L) (F (F L L) L)) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L)))
    ⟨468281250000,484140625000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk55 : verify (shadow 7)
    (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L (F L (F L L)))))))
    ⟨484140625000,500000000000,0,5000000000⟩ = true := by decide +kernel

theorem shadow7 : verify (shadow 7)
    (F (F (F (F (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L))))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))))) (F (F (F (F (F (F (F L L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L))))))) (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))))) (F (F (F (F (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F (F L L) L)))) (F (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))) (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))))) (F (F (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F L L) (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L)))))) (F (F (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L L) (F L L))))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L (F L L)))) (F (F (F (F L L) (F L L)) (F (F (F L L) (F L (F L L))) (F (F L L) (F (F L L) (F L L))))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L)))))) (F (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L (F L L))))) (F (F (F (F L (F L L)) (F (F L L) (F (F L L) (F L L)))) (F (F (F (F L L) L) L) (F (F L L) L))) (F (F (F (F L L) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) L))))) (F (F (F (F (F L (F L L)) (F (F L (F L L)) (F (F L L) (F (F L L) (F L L))))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L))))) (F (F (F (F (F (F L L) L) L) (F (F L L) L)) (F L L)) (F (F (F L L) L) L))) (F (F (F (F (F L (F L (F L L))) (F (F L L) (F (F L L) (F L L)))) (F (F (F (F L L) L) L) (F (F L L) L))) (F (F (F (F L (F L (F L L))) (F (F L L) L)) (F (F (F L L) (F (F L L) L)) (F L L))) (F (F L L) L))) (F (F (F L L) L) (F L L))))) (F (F (F (F (F (F (F (F (F L L) L) L) (F L L)) L) (F (F L L) L)) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L (F L (F L L)))))))))))
    ⟨246250000000,500000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk1 chunk2) (joinBoxes (joinBoxes chunk3 chunk4) (joinBoxes chunk5 chunk6))) (joinBoxes (joinBoxes (joinBoxes chunk7 chunk8) (joinBoxes chunk9 chunk10)) (joinBoxes (joinBoxes chunk11 chunk12) (joinBoxes chunk13 chunk14)))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk15 chunk16) (joinBoxes chunk17 chunk18)) (joinBoxes (joinBoxes chunk19 chunk20) (joinBoxes chunk21 chunk22))) (joinBoxes (joinBoxes (joinBoxes chunk23 chunk24) (joinBoxes chunk25 chunk26)) (joinBoxes (joinBoxes chunk27 chunk28) (joinBoxes chunk29 chunk30))))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk31 chunk32) (joinBoxes chunk33 chunk34)) (joinBoxes (joinBoxes chunk35 chunk36) (joinBoxes chunk37 chunk38))) (joinBoxes (joinBoxes (joinBoxes chunk39 chunk40) (joinBoxes chunk41 chunk42)) (joinBoxes chunk43 chunk44))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk45 chunk46) (joinBoxes chunk47 chunk48)) (joinBoxes (joinBoxes chunk49 chunk50) (joinBoxes (joinBoxes chunk51 chunk52) chunk53))) (joinBoxes chunk54 chunk55))))

private theorem chunk56 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L)))
    ⟨246250000000,257421875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk57 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F L L) (F L L)))
    ⟨246250000000,257421875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk58 : verify (shadow 0)
    (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨257421875000,268593750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk59 : verify (shadow 0)
    (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨257421875000,268593750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk60 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨268593750000,279765625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk61 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨268593750000,279765625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk62 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨279765625000,290937500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk63 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨279765625000,290937500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk64 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨290937500000,302109375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk65 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨290937500000,302109375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk66 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨302109375000,313281250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk67 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨302109375000,313281250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk68 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))
    ⟨313281250000,324453125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk69 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨313281250000,324453125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk70 : verify (shadow 0)
    (F (F (F (F (F L L) L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F L L) (F (F L L) (F L L)))))
    ⟨324453125000,335625000000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk71 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))
    ⟨324453125000,335625000000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk72 : verify (shadow 0)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) L) L) (F L (F L (F L L)))))
    ⟨335625000000,346796875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk73 : verify (shadow 0)
    (F (F (F (F (F L L) L) (F L L)) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))
    ⟨335625000000,346796875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk74 : verify (shadow 0)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) L) L) (F L L)))
    ⟨346796875000,357968750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk75 : verify (shadow 0)
    (F (F (F (F (F L L) L) L) (F L (F L (F L L)))) (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨346796875000,357968750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk76 : verify (shadow 0)
    (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L))))
    ⟨357968750000,369140625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk77 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) L)) (F (F L L) (F L L)))
    ⟨357968750000,369140625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk78 : verify (shadow 0)
    (F (F (F (F (F L L) L) L) (F L L)) (F L (F L L)))
    ⟨369140625000,380312500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk79 : verify (shadow 0)
    (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨369140625000,380312500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk80 : verify (shadow 0)
    (F (F (F L (F L L)) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) L)))
    ⟨380312500000,391484375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk81 : verify (shadow 0)
    (F (F (F (F (F L L) (F L L)) (F (F L L) L)) (F L L)) (F (F L L) L))
    ⟨380312500000,391484375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk82 : verify (shadow 0)
    (F (F (F (F (F (F L L) L) L) (F L L)) (F L L)) (F (F L (F L L)) (F L (F L (F L (F L L))))))
    ⟨391484375000,402656250000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk83 : verify (shadow 0)
    (F (F L L) (F L (F L (F L (F L L)))))
    ⟨402656250000,413828125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk84 : verify (shadow 0)
    (F (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L L))))) (F (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L L)) (F (F L L) L))))
    ⟨402656250000,413828125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk85 : verify (shadow 0)
    (F (F L (F L (F L L))) (F (F (F L L) (F L (F L L))) (F (F L (F L (F L L))) (F (F (F L L) L) L))))
    ⟨413828125000,419414062500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk86 : verify (shadow 0)
    (F (F (F L (F L (F L (F L L)))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) L) L))) (F (F (F (F (F L L) L) L) L) (F L L)))
    ⟨419414062500,425000000000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk87 : verify (shadow 0)
    (F (F (F (F (F (F L L) L) L) (F L L)) (F L L)) (F (F L L) (F L (F L (F L L)))))
    ⟨413828125000,425000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem shadow0 : verify (shadow 0)
    (F (F (F (F (F (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F L L) (F L L)))) (F (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))) (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L)))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F L L) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L)))))))) (F (F (F (F (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) L) L) (F L (F L (F L L))))) (F (F (F (F (F L L) L) (F L L)) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))) (F (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) L) L) (F L L))) (F (F (F (F (F L L) L) L) (F L (F L (F L L)))) (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L)))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) L) L) (F L L)) (F L (F L L))) (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))) (F (F (F (F (F (F L (F L L)) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) L))) (F (F (F (F (F L L) (F L L)) (F (F L L) L)) (F L L)) (F (F L L) L))) (F (F (F (F (F (F L L) L) L) (F L L)) (F L L)) (F (F L (F L L)) (F L (F L (F L (F L L))))))) (F (F (F (F L L) (F L (F L (F L (F L L))))) (F (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L L))))) (F (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L L)) (F (F L L) L))))) (F (F (F (F L (F L (F L L))) (F (F (F L L) (F L (F L L))) (F (F L (F L (F L L))) (F (F (F L L) L) L)))) (F (F (F L (F L (F L (F L L)))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) L) L))) (F (F (F (F (F L L) L) L) L) (F L L)))) (F (F (F (F (F (F L L) L) L) (F L L)) (F L L)) (F (F L L) (F L (F L (F L L))))))))))
    ⟨246250000000,425000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk56 chunk57) (joinBoxes chunk58 chunk59)) (joinBoxes (joinBoxes chunk60 chunk61) (joinBoxes chunk62 chunk63))) (joinBoxes (joinBoxes (joinBoxes chunk64 chunk65) (joinBoxes chunk66 chunk67)) (joinBoxes (joinBoxes chunk68 chunk69) (joinBoxes chunk70 chunk71)))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk72 chunk73) (joinBoxes chunk74 chunk75)) (joinBoxes (joinBoxes chunk76 chunk77) (joinBoxes chunk78 chunk79))) (joinBoxes (joinBoxes (joinBoxes chunk80 chunk81) chunk82) (joinBoxes (joinBoxes chunk83 chunk84) (joinBoxes (joinBoxes chunk85 chunk86) chunk87)))))

private theorem chunk88 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨246250000000,257734375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk89 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨246250000000,257734375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk90 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨257734375000,269218750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk91 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨257734375000,269218750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk92 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨269218750000,280703125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk93 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨269218750000,280703125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk94 : verify (shadow 1)
    (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) (F L (F L L)))))
    ⟨280703125000,292187500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk95 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨280703125000,292187500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk96 : verify (shadow 1)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) L) (F L L)))
    ⟨292187500000,303671875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk97 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L))) (F (F L (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨292187500000,303671875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk98 : verify (shadow 1)
    (F (F (F L (F L (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) (F L L)) L)))
    ⟨303671875000,315156250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk99 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F L L) (F L L)))
    ⟨303671875000,315156250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk100 : verify (shadow 1)
    (F (F (F L L) (F L L)) (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))))
    ⟨315156250000,326640625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk101 : verify (shadow 1)
    (F (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))
    ⟨315156250000,326640625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk102 : verify (shadow 1)
    (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) L) L) (F L L))) (F (F (F (F (F L L) L) L) (F L L)) (F (F L L) (F L L))))
    ⟨326640625000,338125000000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk103 : verify (shadow 1)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))
    ⟨338125000000,349609375000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk104 : verify (shadow 1)
    (F (F (F L (F L (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L))))
    ⟨349609375000,361093750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk105 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) L)) (F (F L L) (F L L)))
    ⟨349609375000,361093750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk106 : verify (shadow 1)
    (F (F (F (F (F (F (F L L) L) L) (F L L)) (F L L)) (F (F L L) L)) (F (F L L) (F (F L L) (F L (F L L)))))
    ⟨361093750000,384062500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk107 : verify (shadow 1)
    (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))
    ⟨384062500000,395546875000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk108 : verify (shadow 1)
    (F (F (F L L) (F (F L L) (F L (F L L)))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))
    ⟨395546875000,407031250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk109 : verify (shadow 1)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) L)) (F (F (F (F L L) L) L) (F L L)))
    ⟨395546875000,407031250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk110 : verify (shadow 1)
    (F (F (F (F (F (F L L) (F (F L L) L)) (F (F (F (F L L) L) L) L)) (F (F L L) L)) (F (F (F (F L L) L) L) (F L L))) (F (F (F L L) L) (F L L)))
    ⟨407031250000,418515625000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk111 : verify (shadow 1)
    (F (F (F (F L L) (F L L)) (F (F L (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L (F L L))))))
    ⟨418515625000,430000000000,0,5000000000⟩ = true := by decide +kernel

theorem shadow1 : verify (shadow 1)
    (F (F (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) (F L (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))) (F (F (F (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) L) (F L L))) (F (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L))) (F (F L (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F L (F L (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) (F L L)) L))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F (F L (F L L)) (F (F L L) (F L L))))) (F (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) L) L) (F L L))) (F (F (F (F (F L L) L) L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F L (F L (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L)))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) L)) (F (F L L) (F L L))))) (F (F (F (F (F (F (F L L) L) L) (F L L)) (F L L)) (F (F L L) L)) (F (F L L) (F (F L L) (F L (F L L)))))) (F (F (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F L L) (F (F L L) (F L (F L L)))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) L)))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) L)) (F (F (F (F L L) L) L) (F L L))))) (F (F (F (F (F (F (F L L) (F (F L L) L)) (F (F (F (F L L) L) L) L)) (F (F L L) L)) (F (F (F (F L L) L) L) (F L L))) (F (F (F L L) L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L (F L L))))))))))
    ⟨246250000000,430000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk88 chunk89) (joinBoxes chunk90 chunk91)) (joinBoxes (joinBoxes chunk92 chunk93) (joinBoxes chunk94 chunk95))) (joinBoxes (joinBoxes (joinBoxes chunk96 chunk97) (joinBoxes chunk98 chunk99)) (joinBoxes (joinBoxes chunk100 chunk101) chunk102))) (joinBoxes (joinBoxes (joinBoxes chunk103 (joinBoxes chunk104 chunk105)) chunk106) (joinBoxes (joinBoxes chunk107 (joinBoxes chunk108 chunk109)) (joinBoxes chunk110 chunk111))))

private theorem chunk112 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨246250000000,258046875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk113 : verify (shadow 2)
    (F (F (F (F (F L L) L) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨246250000000,258046875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk114 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) L) (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨258046875000,269843750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk115 : verify (shadow 2)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨258046875000,269843750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk116 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) L) L)) (F (F L L) (F L (F L (F L L)))))
    ⟨269843750000,281640625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk117 : verify (shadow 2)
    (F (F (F (F L L) L) (F (F L L) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨269843750000,281640625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk118 : verify (shadow 2)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) L) (F (F L L) L)))
    ⟨281640625000,293437500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk119 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L)))
    ⟨281640625000,293437500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk120 : verify (shadow 2)
    (F (F (F L L) (F L L)) (F (F L L) (F L (F L (F L L)))))
    ⟨293437500000,305234375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk121 : verify (shadow 2)
    (F (F (F L L) (F (F L L) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨293437500000,305234375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk122 : verify (shadow 2)
    (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) L)))
    ⟨305234375000,317031250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk123 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) L)) (F (F L L) (F L L)))
    ⟨305234375000,317031250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk124 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L (F L L)) (F (F L L) (F L L)))))))
    ⟨317031250000,340625000000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk125 : verify (shadow 2)
    (F (F (F L L) (F L (F L L))) (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨340625000000,352421875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk126 : verify (shadow 2)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) L)))
    ⟨340625000000,352421875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk127 : verify (shadow 2)
    (F (F (F (F (F (F L L) (F L L)) (F (F (F L L) L) (F L L))) (F (F (F L L) (F L L)) (F L L))) (F (F (F (F L L) L) (F L L)) (F L L))) (F (F (F (F L L) L) (F L L)) (F (F L L) (F L L))))
    ⟨352421875000,364218750000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk128 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨364218750000,387812500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk129 : verify (shadow 2)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L (F L L))))))
    ⟨387812500000,399609375000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk130 : verify (shadow 2)
    (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L)))
    ⟨399609375000,411406250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk131 : verify (shadow 2)
    (F (F (F L L) (F (F L (F L L)) (F L (F L L)))) (F (F L L) (F (F L (F L L)) (F L (F L L)))))
    ⟨399609375000,411406250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk132 : verify (shadow 2)
    (F (F (F (F (F (F L L) L) (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L (F L L)) (F L (F L L)))) (F (F L L) (F (F L L) L))))
    ⟨411406250000,423203125000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk133 : verify (shadow 2)
    (F (F (F (F L L) (F L L)) (F (F L (F L (F L L))) (F L (F (F L L) L)))) (F (F (F L L) (F L L)) (F (F L L) L)))
    ⟨423203125000,435000000000,0,5000000000⟩ = true := by decide +kernel

theorem shadow2 : verify (shadow 2)
    (F (F (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) L) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) L) (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) L) L)) (F (F L L) (F L (F L (F L L))))) (F (F (F (F L L) L) (F (F L L) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) L) (F (F L L) L))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L (F L (F L L))))) (F (F (F L L) (F (F L L) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) L))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L (F L L)) (F (F L L) (F L L))))))))) (F (F (F (F (F (F (F L L) (F L (F L L))) (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) L)))) (F (F (F (F (F (F L L) (F L L)) (F (F (F L L) L) (F L L))) (F (F (F L L) (F L L)) (F L L))) (F (F (F (F L L) L) (F L L)) (F L L))) (F (F (F (F L L) L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L (F L L)))))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) L)) (F (F (F (F L L) L) (F (F L L) L)) (F L L))) (F (F (F L L) (F (F L (F L L)) (F L (F L L)))) (F (F L L) (F (F L (F L L)) (F L (F L L))))))) (F (F (F (F (F (F (F L L) L) (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L (F L L)) (F L (F L L)))) (F (F L L) (F (F L L) L)))) (F (F (F (F L L) (F L L)) (F (F L (F L (F L L))) (F L (F (F L L) L)))) (F (F (F L L) (F L L)) (F (F L L) L)))))))
    ⟨246250000000,435000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk112 chunk113) (joinBoxes chunk114 chunk115)) (joinBoxes (joinBoxes chunk116 chunk117) (joinBoxes chunk118 chunk119))) (joinBoxes (joinBoxes (joinBoxes chunk120 chunk121) (joinBoxes chunk122 chunk123)) chunk124)) (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk125 chunk126) chunk127) chunk128) (joinBoxes (joinBoxes chunk129 (joinBoxes chunk130 chunk131)) (joinBoxes chunk132 chunk133))))

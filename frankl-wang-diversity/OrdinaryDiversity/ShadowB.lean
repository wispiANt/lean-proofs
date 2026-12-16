module

public import OrdinaryDiversity.Barrier

@[expose] public section

namespace FranklWang.Barrier
open Tree (leaf fork)
local notation "L" => leaf
local notation "F" => fork
set_option maxHeartbeats 80000000


private theorem chunk1 : verify (shadow 3)
    (F (F (F L L) (F L (F L (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨246250000000,258359375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk2 : verify (shadow 3)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨246250000000,258359375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk3 : verify (shadow 3)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F L L) L) (F L (F L L))))
    ⟨258359375000,270468750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk4 : verify (shadow 3)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨258359375000,270468750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk5 : verify (shadow 3)
    (F (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L)))) (F (F (F (F L (F L L)) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))
    ⟨270468750000,282578125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk6 : verify (shadow 3)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) (F L L)) L) (F (F L L) L)))
    ⟨270468750000,282578125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk7 : verify (shadow 3)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨282578125000,294687500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk8 : verify (shadow 3)
    (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L L)))))
    ⟨294687500000,306796875000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk9 : verify (shadow 3)
    (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨306796875000,318906250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk10 : verify (shadow 3)
    (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L L))))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨306796875000,318906250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk11 : verify (shadow 3)
    (F (F (F (F (F L (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L))))
    ⟨318906250000,331015625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk12 : verify (shadow 3)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F L L) L)) (F (F L L) (F L L)))
    ⟨318906250000,331015625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk13 : verify (shadow 3)
    (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨331015625000,343125000000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk14 : verify (shadow 3)
    (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨343125000000,355234375000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk15 : verify (shadow 3)
    (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F L L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨355234375000,367343750000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk16 : verify (shadow 3)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L L) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L))))))
    ⟨367343750000,379453125000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk17 : verify (shadow 3)
    (F (F (F L L) (F L (F L (F L L)))) (F (F L (F L L)) (F (F L (F L (F L L))) (F (F L (F L L)) (F L L)))))
    ⟨379453125000,391562500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk18 : verify (shadow 3)
    (F (F (F (F (F L L) (F L (F L L))) (F (F L (F L L)) (F L L))) (F (F (F L L) L) L)) (F (F (F (F L L) L) L) (F L L)))
    ⟨379453125000,391562500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk19 : verify (shadow 3)
    (F (F (F (F (F L (F L L)) (F (F L L) (F (F L L) L))) (F (F (F L L) L) (F L L))) (F (F (F (F (F L L) L) (F L L)) (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L)))
    ⟨391562500000,403671875000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk20 : verify (shadow 3)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L))))
    ⟨403671875000,415781250000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk21 : verify (shadow 3)
    (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨415781250000,427890625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk22 : verify (shadow 3)
    (F (F (F L (F L (F L L))) (F L (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨415781250000,427890625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk23 : verify (shadow 3)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) L) (F L L)))
    ⟨427890625000,440000000000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk24 : verify (shadow 3)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L)))
    ⟨427890625000,440000000000,2500000000,5000000000⟩ = true := by decide +kernel

theorem shadow3 : verify (shadow 3)
    (F (F (F (F (F (F (F (F L L) (F L (F L (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F L L) L) (F L (F L L)))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L (F L L)))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F L (F L (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L)))) (F (F (F (F L (F L L)) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L)))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) (F L L)) L) (F (F L L) L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L L))))) (F (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L (F L L))))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L)))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F L L)) (F (F (F (F L L) L) (F L L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L L) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L)))))) (F (F (F (F L L) (F L (F L (F L L)))) (F (F L (F L L)) (F (F L (F L (F L L))) (F (F L (F L L)) (F L L))))) (F (F (F (F (F L L) (F L (F L L))) (F (F L (F L L)) (F L L))) (F (F (F L L) L) L)) (F (F (F (F L L) L) L) (F L L)))))) (F (F (F (F (F (F (F L (F L L)) (F (F L L) (F (F L L) L))) (F (F (F L L) L) (F L L))) (F (F (F (F (F L L) L) (F L L)) (F (F L L) L)) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L))))) (F (F (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F L (F L (F L L))) (F L (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) L) (F L L))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F L L))))))))
    ⟨246250000000,440000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk1 chunk2) (joinBoxes chunk3 chunk4)) (joinBoxes (joinBoxes chunk5 chunk6) chunk7)) (joinBoxes (joinBoxes chunk8 (joinBoxes chunk9 chunk10)) (joinBoxes (joinBoxes chunk11 chunk12) chunk13))) (joinBoxes (joinBoxes (joinBoxes chunk14 chunk15) (joinBoxes chunk16 (joinBoxes chunk17 chunk18))) (joinBoxes (joinBoxes chunk19 chunk20) (joinBoxes (joinBoxes chunk21 chunk22) (joinBoxes chunk23 chunk24)))))

private theorem chunk25 : verify (shadow 4)
    (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L))))
    ⟨246250000000,258671875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk26 : verify (shadow 4)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨246250000000,258671875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk27 : verify (shadow 4)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L (F L L))))))
    ⟨258671875000,271093750000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk28 : verify (shadow 4)
    (F (F (F L L) (F L L)) (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))))
    ⟨271093750000,283515625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk29 : verify (shadow 4)
    (F (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨271093750000,283515625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk30 : verify (shadow 4)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨283515625000,289726562500,0,2500000000⟩ = true := by decide +kernel

private theorem chunk31 : verify (shadow 4)
    (F (F (F (F (F (F L L) L) L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L)))
    ⟨289726562500,295937500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk32 : verify (shadow 4)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F L L) L) (F L L)))
    ⟨283515625000,295937500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk33 : verify (shadow 4)
    (F (F (F (F (F (F L L) L) L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨295937500000,308359375000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk34 : verify (shadow 4)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨308359375000,320781250000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk35 : verify (shadow 4)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨320781250000,333203125000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk36 : verify (shadow 4)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))
    ⟨333203125000,345625000000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk37 : verify (shadow 4)
    (F (F (F L L) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨345625000000,358046875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk38 : verify (shadow 4)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L))) (F (F (F (F L L) L) (F L L)) (F L L)))
    ⟨345625000000,358046875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk39 : verify (shadow 4)
    (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L))) (F (F (F (F L L) L) L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨358046875000,370468750000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk40 : verify (shadow 4)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨370468750000,395312500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk41 : verify (shadow 4)
    (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L)))))
    ⟨395312500000,407734375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk42 : verify (shadow 4)
    (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨395312500000,407734375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk43 : verify (shadow 4)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨407734375000,420156250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk44 : verify (shadow 4)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨407734375000,420156250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk45 : verify (shadow 4)
    (F (F (F (F (F (F L L) L) (F L L)) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))))
    ⟨420156250000,432578125000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk46 : verify (shadow 4)
    (F (F (F (F L L) (F L L)) (F (F L (F (F L L) (F L L))) (F L (F (F L L) (F L L))))) (F (F (F L L) (F L L)) (F (F L (F (F L L) (F L L))) (F L (F (F L L) (F L L))))))
    ⟨432578125000,445000000000,0,5000000000⟩ = true := by decide +kernel

theorem shadow4 : verify (shadow 4)
    (F (F (F (F (F (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) (F L L)) (F L L)))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L (F L L))))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F (F L (F L L)) (F (F L L) (F L L))))) (F (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F (F (F L L) L) L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F L L)))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))) (F (F (F L L) L) (F L L)))))) (F (F (F (F (F (F (F (F L L) L) L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))))) (F (F (F (F (F (F (F L L) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L))) (F (F (F (F L L) L) (F L L)) (F L L)))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L))) (F (F (F (F L L) L) L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F (F L L) (F L L))))) (F (F (F L (F L L)) (F L (F L L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) L) (F L L)) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L (F (F L L) (F L L))) (F L (F (F L L) (F L L))))) (F (F (F L L) (F L L)) (F (F L (F (F L L) (F L L))) (F L (F (F L L) (F L L))))))))))
    ⟨246250000000,445000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk25 chunk26) chunk27) (joinBoxes (joinBoxes chunk28 chunk29) (joinBoxes (joinBoxes chunk30 chunk31) chunk32))) (joinBoxes (joinBoxes chunk33 chunk34) (joinBoxes chunk35 chunk36))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk37 chunk38) chunk39) chunk40) (joinBoxes (joinBoxes (joinBoxes chunk41 chunk42) (joinBoxes chunk43 chunk44)) (joinBoxes chunk45 chunk46))))

private theorem chunk47 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) L) (F (F L (F L L)) L)) (F (F L L) (F L L)))
    ⟨246250000000,258984375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk48 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F L (F L L)) (F (F L L) (F L (F L L)))))
    ⟨246250000000,258984375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk49 : verify (shadow 5)
    (F (F (F (F L L) (F (F L L) (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨258984375000,271718750000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk50 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨258984375000,271718750000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk51 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨271718750000,284453125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk52 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨271718750000,284453125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk53 : verify (shadow 5)
    (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) L)) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F (F L L) (F L L)))))
    ⟨284453125000,297187500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk54 : verify (shadow 5)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L L) (F L (F L L)))) (F (F L L) (F (F L (F L L)) (F (F L L) (F L (F L L)))))))
    ⟨297187500000,309921875000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk55 : verify (shadow 5)
    (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L (F L L)))))
    ⟨309921875000,322656250000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk56 : verify (shadow 5)
    (F (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) L) L)))
    ⟨309921875000,322656250000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk57 : verify (shadow 5)
    (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L))))
    ⟨322656250000,335390625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk58 : verify (shadow 5)
    (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) (F L L)))
    ⟨322656250000,335390625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk59 : verify (shadow 5)
    (F (F (F (F (F (F L L) L) (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨335390625000,348125000000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk60 : verify (shadow 5)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨348125000000,360859375000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk61 : verify (shadow 5)
    (F (F (F (F L (F L L)) (F L L)) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L L) (F L (F L L))))))
    ⟨360859375000,373593750000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk62 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨373593750000,386328125000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk63 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨373593750000,386328125000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk64 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨386328125000,399062500000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk65 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨386328125000,399062500000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk66 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L))) (F (F (F (F L L) L) (F L L)) (F (F L L) L)))
    ⟨399062500000,411796875000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk67 : verify (shadow 5)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L))) (F (F L L) (F L L)))
    ⟨399062500000,411796875000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk68 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨411796875000,424531250000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk69 : verify (shadow 5)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨424531250000,437265625000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk70 : verify (shadow 5)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨424531250000,437265625000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk71 : verify (shadow 5)
    (F (F (F (F (F (F L L) (F L L)) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F L L) (F (F L L) L))))
    ⟨437265625000,450000000000,0,5000000000⟩ = true := by decide +kernel

theorem shadow5 : verify (shadow 5)
    (F (F (F (F (F (F (F (F (F (F L L) (F L L)) L) (F (F L (F L L)) L)) (F (F L L) (F L L))) (F (F (F (F (F L L) (F L L)) L) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F L (F L L)) (F (F L L) (F L (F L L)))))) (F (F (F (F (F L L) (F (F L L) (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) L)) (F (F L L) (F L L))) (F (F (F (F L L) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F L L) (F (F L L) (F L L))))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F (F L L) (F L (F L L)))) (F (F L L) (F (F L (F L L)) (F (F L L) (F L (F L L))))))) (F (F (F (F L L) (F L L)) (F (F L L) (F (F L L) (F L (F L L))))) (F (F (F (F L (F L L)) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F (F L L) L) L))))) (F (F (F (F (F (F L L) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) L) (F L L)))) (F (F (F (F (F (F L L) L) (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L (F L L)) (F L L)) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L L) (F L (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))) (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) L) (F L L))) (F (F (F (F L L) L) (F L L)) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L L))) (F (F L L) (F L L)))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F (F L L) L) (F (F L L) L)) (F L (F L L)))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L L) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F L L) (F L L)) (F (F L L) (F L (F L L)))) (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F L L) (F (F L L) L))))))))
    ⟨246250000000,450000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk47 chunk48) (joinBoxes chunk49 chunk50)) (joinBoxes (joinBoxes chunk51 chunk52) chunk53)) (joinBoxes (joinBoxes chunk54 (joinBoxes chunk55 chunk56)) (joinBoxes (joinBoxes chunk57 chunk58) chunk59))) (joinBoxes (joinBoxes (joinBoxes chunk60 chunk61) (joinBoxes (joinBoxes chunk62 chunk63) (joinBoxes chunk64 chunk65))) (joinBoxes (joinBoxes (joinBoxes chunk66 chunk67) chunk68) (joinBoxes (joinBoxes chunk69 chunk70) chunk71))))

private theorem chunk72 : verify (shadow 6)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L))))))
    ⟨246250000000,254179687500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk73 : verify (shadow 6)
    (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F L L)) (F (F L L) L)))
    ⟨254179687500,262109375000,0,2500000000⟩ = true := by decide +kernel

private theorem chunk74 : verify (shadow 6)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F L L) (F (F L L) L)))
    ⟨254179687500,262109375000,2500000000,5000000000⟩ = true := by decide +kernel

private theorem chunk75 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨262109375000,277968750000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk76 : verify (shadow 6)
    (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L L) (F L (F L L))))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L (F L L)) (F L L)))))
    ⟨277968750000,293828125000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk77 : verify (shadow 6)
    (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨293828125000,301757812500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk78 : verify (shadow 6)
    (F (F (F (F L (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) L) (F L L))))
    ⟨301757812500,309687500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk79 : verify (shadow 6)
    (F (F (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨309687500000,317617187500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk80 : verify (shadow 6)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨317617187500,325546875000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk81 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨325546875000,341406250000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk82 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨341406250000,357265625000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk83 : verify (shadow 6)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨357265625000,365195312500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk84 : verify (shadow 6)
    (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L (F L L))) (F (F L L) (F (F L L) (F L L)))))
    ⟨365195312500,373125000000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk85 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L L)))))
    ⟨373125000000,381054687500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk86 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L L)))))
    ⟨381054687500,388984375000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk87 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) L)) (F (F L L) (F L L))))
    ⟨388984375000,396914062500,0,5000000000⟩ = true := by decide +kernel

private theorem chunk88 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))
    ⟨396914062500,404843750000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk89 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨404843750000,420703125000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk90 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨420703125000,436562500000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk91 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨436562500000,452421875000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk92 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨452421875000,468281250000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk93 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨468281250000,484140625000,0,5000000000⟩ = true := by decide +kernel

private theorem chunk94 : verify (shadow 6)
    (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))
    ⟨484140625000,500000000000,0,5000000000⟩ = true := by decide +kernel

theorem shadow6 : verify (shadow 6)
    (F (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))))) (F (F (F (F (F (F L L) L) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F (F L L) L) (F L L)) (F (F L L) L))) (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F L (F L L)))) (F (F L L) (F (F L L) L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F L L) (F L L)) (F (F L (F L L)) (F (F L L) (F L (F L L))))) (F (F (F L L) (F L (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L (F L L)) (F L L))))) (F (F (F (F L (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L (F L L)) (F L L)) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F L L) (F L L)) (F (F (F L L) L) (F L L))))))) (F (F (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) L)) (F (F L L) L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F L (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L (F L L))) (F (F L L) (F (F L L) (F L L))))))))) (F (F (F (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) (F L L))) (F (F L L) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F L L)) (F (F (F L L) (F L L)) (F L L))) (F (F (F L L) (F (F L L) L)) (F (F L L) (F L L)))) (F (F (F (F (F L L) (F L L)) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))))) (F (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))) (F (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L))))) (F (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))) (F (F (F (F L L) (F L L)) (F (F L L) (F L L))) (F (F (F L L) (F L L)) (F (F L L) (F L L)))))))))
    ⟨246250000000,500000000000,0,5000000000⟩ = true :=
    (joinBoxes (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk72 (joinBoxes chunk73 chunk74)) chunk75) (joinBoxes chunk76 (joinBoxes chunk77 chunk78))) (joinBoxes (joinBoxes (joinBoxes chunk79 chunk80) chunk81) (joinBoxes chunk82 (joinBoxes chunk83 chunk84)))) (joinBoxes (joinBoxes (joinBoxes (joinBoxes chunk85 chunk86) (joinBoxes chunk87 chunk88)) (joinBoxes chunk89 chunk90)) (joinBoxes (joinBoxes chunk91 chunk92) (joinBoxes chunk93 chunk94))))

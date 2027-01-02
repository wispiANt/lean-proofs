module

public import Green24.Batch4Part6

@[expose] public section

namespace Green24.Run
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem g4_179_0 : ∃ t, scan false 179 4 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g4_179_1 : ∃ t, scan true 179 4 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

theorem chunk4_179 : Block 4 179 180 :=
  cons (both g4_179_0 g4_179_1) (
  empty 4 180)

theorem batch4 : Block 4 11 180 :=
  join chunk4_11 (
  join chunk4_35 (
  join chunk4_59 (
  join chunk4_83 (
  join chunk4_107 (
  join chunk4_131 (
  join chunk4_155 (
  chunk4_179)))))))

end Green24.Run

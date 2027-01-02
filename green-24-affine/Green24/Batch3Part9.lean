module

public import Green24.Batch3Part8

@[expose] public section

namespace Green24.Run
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem g3_228_0 : ∃ t, scan false 228 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_228_1 : ∃ t, scan true 228 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_229_0 : ∃ t, scan false 229 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_229_1 : ∃ t, scan true 229 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_230_0 : ∃ t, scan false 230 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_230_1 : ∃ t, scan true 230 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_231_0 : ∃ t, scan false 231 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_231_1 : ∃ t, scan true 231 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_232_0 : ∃ t, scan false 232 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_232_1 : ∃ t, scan true 232 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_233_0 : ∃ t, scan false 233 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_233_1 : ∃ t, scan true 233 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_234_0 : ∃ t, scan false 234 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_234_1 : ∃ t, scan true 234 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_235_0 : ∃ t, scan false 235 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_235_1 : ∃ t, scan true 235 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_236_0 : ∃ t, scan false 236 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_236_1 : ∃ t, scan true 236 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_237_0 : ∃ t, scan false 237 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_237_1 : ∃ t, scan true 237 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_238_0 : ∃ t, scan false 238 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_238_1 : ∃ t, scan true 238 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_239_0 : ∃ t, scan false 239 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_239_1 : ∃ t, scan true 239 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

theorem chunk3_228 : Block 3 228 240 :=
  cons (both g3_228_0 g3_228_1) (
  cons (both g3_229_0 g3_229_1) (
  cons (both g3_230_0 g3_230_1) (
  cons (both g3_231_0 g3_231_1) (
  cons (both g3_232_0 g3_232_1) (
  cons (both g3_233_0 g3_233_1) (
  cons (both g3_234_0 g3_234_1) (
  cons (both g3_235_0 g3_235_1) (
  cons (both g3_236_0 g3_236_1) (
  cons (both g3_237_0 g3_237_1) (
  cons (both g3_238_0 g3_238_1) (
  cons (both g3_239_0 g3_239_1) (
  empty 3 240))))))))))))

theorem batch3 : Block 3 12 240 :=
  join chunk3_12 (
  join chunk3_36 (
  join chunk3_60 (
  join chunk3_84 (
  join chunk3_108 (
  join chunk3_132 (
  join chunk3_156 (
  join chunk3_180 (
  join chunk3_204 (
  chunk3_228)))))))))

end Green24.Run

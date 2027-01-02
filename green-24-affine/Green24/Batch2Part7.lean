module

public import Green24.Batch2Part6

@[expose] public section

namespace Green24.Run
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem g2_181_0 : ∃ t, scan false 181 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_181_1 : ∃ t, scan true 181 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_182_0 : ∃ t, scan false 182 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_182_1 : ∃ t, scan true 182 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_183_0 : ∃ t, scan false 183 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_183_1 : ∃ t, scan true 183 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_184_0 : ∃ t, scan false 184 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_184_1 : ∃ t, scan true 184 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_185_0 : ∃ t, scan false 185 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_185_1 : ∃ t, scan true 185 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_186_0 : ∃ t, scan false 186 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_186_1 : ∃ t, scan true 186 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_187_0 : ∃ t, scan false 187 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_187_1 : ∃ t, scan true 187 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_188_0 : ∃ t, scan false 188 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_188_1 : ∃ t, scan true 188 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_189_0 : ∃ t, scan false 189 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_189_1 : ∃ t, scan true 189 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_190_0 : ∃ t, scan false 190 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_190_1 : ∃ t, scan true 190 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_191_0 : ∃ t, scan false 191 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_191_1 : ∃ t, scan true 191 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_192_0 : ∃ t, scan false 192 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_192_1 : ∃ t, scan true 192 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_193_0 : ∃ t, scan false 193 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_193_1 : ∃ t, scan true 193 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_194_0 : ∃ t, scan false 194 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_194_1 : ∃ t, scan true 194 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_195_0 : ∃ t, scan false 195 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_195_1 : ∃ t, scan true 195 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_196_0 : ∃ t, scan false 196 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_196_1 : ∃ t, scan true 196 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_197_0 : ∃ t, scan false 197 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_197_1 : ∃ t, scan true 197 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_198_0 : ∃ t, scan false 198 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_198_1 : ∃ t, scan true 198 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_199_0 : ∃ t, scan false 199 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_199_1 : ∃ t, scan true 199 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

theorem chunk2_181 : Block 2 181 200 :=
  cons (both g2_181_0 g2_181_1) (
  cons (both g2_182_0 g2_182_1) (
  cons (both g2_183_0 g2_183_1) (
  cons (both g2_184_0 g2_184_1) (
  cons (both g2_185_0 g2_185_1) (
  cons (both g2_186_0 g2_186_1) (
  cons (both g2_187_0 g2_187_1) (
  cons (both g2_188_0 g2_188_1) (
  cons (both g2_189_0 g2_189_1) (
  cons (both g2_190_0 g2_190_1) (
  cons (both g2_191_0 g2_191_1) (
  cons (both g2_192_0 g2_192_1) (
  cons (both g2_193_0 g2_193_1) (
  cons (both g2_194_0 g2_194_1) (
  cons (both g2_195_0 g2_195_1) (
  cons (both g2_196_0 g2_196_1) (
  cons (both g2_197_0 g2_197_1) (
  cons (both g2_198_0 g2_198_1) (
  cons (both g2_199_0 g2_199_1) (
  empty 2 200)))))))))))))))))))

theorem batch2 : Block 2 13 200 :=
  join chunk2_13 (
  join chunk2_37 (
  join chunk2_61 (
  join chunk2_85 (
  join chunk2_109 (
  join chunk2_133 (
  join chunk2_157 (
  chunk2_181)))))))

end Green24.Run

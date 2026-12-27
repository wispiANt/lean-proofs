module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 240 through 259. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked240 : row 238 (exAt 240) = true := rfl
theorem checked241 : row 239 (exAt 241) = true := rfl
theorem checked242 : row 240 (exAt 242) = true := rfl
theorem checked243 : row 241 (exAt 243) = true := rfl
theorem checked244 : row 242 (exAt 244) = true := rfl
theorem checked245 : row 243 (exAt 245) = true := rfl
theorem checked246 : row 244 (exAt 246) = true := rfl
theorem checked247 : row 245 (exAt 247) = true := rfl
theorem checked248 : row 246 (exAt 248) = true := rfl
theorem checked249 : row 247 (exAt 249) = true := rfl
theorem checked250 : row 248 (exAt 250) = true := rfl
theorem checked251 : row 249 (exAt 251) = true := rfl
theorem checked252 : row 250 (exAt 252) = true := rfl
theorem checked253 : row 251 (exAt 253) = true := rfl
theorem checked254 : row 252 (exAt 254) = true := rfl
theorem checked255 : row 253 (exAt 255) = true := rfl
theorem checked256 : row 254 (exAt 256) = true := rfl
theorem checked257 : row 255 (exAt 257) = true := rfl
theorem checked258 : row 256 (exAt 258) = true := rfl
theorem checked259 : row 257 (exAt 259) = true := rfl

theorem block240 (n : ℕ) (h1 : 240 ≤ n) (h2 : n < 260) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked240
  · exact checked241
  · exact checked242
  · exact checked243
  · exact checked244
  · exact checked245
  · exact checked246
  · exact checked247
  · exact checked248
  · exact checked249
  · exact checked250
  · exact checked251
  · exact checked252
  · exact checked253
  · exact checked254
  · exact checked255
  · exact checked256
  · exact checked257
  · exact checked258
  · exact checked259

end FangHuang.Fast

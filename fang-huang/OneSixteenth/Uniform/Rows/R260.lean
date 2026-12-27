module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 260 through 279. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked260 : row 258 (exAt 260) = true := rfl
theorem checked261 : row 259 (exAt 261) = true := rfl
theorem checked262 : row 260 (exAt 262) = true := rfl
theorem checked263 : row 261 (exAt 263) = true := rfl
theorem checked264 : row 262 (exAt 264) = true := rfl
theorem checked265 : row 263 (exAt 265) = true := rfl
theorem checked266 : row 264 (exAt 266) = true := rfl
theorem checked267 : row 265 (exAt 267) = true := rfl
theorem checked268 : row 266 (exAt 268) = true := rfl
theorem checked269 : row 267 (exAt 269) = true := rfl
theorem checked270 : row 268 (exAt 270) = true := rfl
theorem checked271 : row 269 (exAt 271) = true := rfl
theorem checked272 : row 270 (exAt 272) = true := rfl
theorem checked273 : row 271 (exAt 273) = true := rfl
theorem checked274 : row 272 (exAt 274) = true := rfl
theorem checked275 : row 273 (exAt 275) = true := rfl
theorem checked276 : row 274 (exAt 276) = true := rfl
theorem checked277 : row 275 (exAt 277) = true := rfl
theorem checked278 : row 276 (exAt 278) = true := rfl
theorem checked279 : row 277 (exAt 279) = true := rfl

theorem block260 (n : ℕ) (h1 : 260 ≤ n) (h2 : n < 280) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked260
  · exact checked261
  · exact checked262
  · exact checked263
  · exact checked264
  · exact checked265
  · exact checked266
  · exact checked267
  · exact checked268
  · exact checked269
  · exact checked270
  · exact checked271
  · exact checked272
  · exact checked273
  · exact checked274
  · exact checked275
  · exact checked276
  · exact checked277
  · exact checked278
  · exact checked279

end FangHuang.Fast

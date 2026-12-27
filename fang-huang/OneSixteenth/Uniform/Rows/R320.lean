module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 320 through 339. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked320 : row 318 (exAt 320) = true := rfl
theorem checked321 : row 319 (exAt 321) = true := rfl
theorem checked322 : row 320 (exAt 322) = true := rfl
theorem checked323 : row 321 (exAt 323) = true := rfl
theorem checked324 : row 322 (exAt 324) = true := rfl
theorem checked325 : row 323 (exAt 325) = true := rfl
theorem checked326 : row 324 (exAt 326) = true := rfl
theorem checked327 : row 325 (exAt 327) = true := rfl
theorem checked328 : row 326 (exAt 328) = true := rfl
theorem checked329 : row 327 (exAt 329) = true := rfl
theorem checked330 : row 328 (exAt 330) = true := rfl
theorem checked331 : row 329 (exAt 331) = true := rfl
theorem checked332 : row 330 (exAt 332) = true := rfl
theorem checked333 : row 331 (exAt 333) = true := rfl
theorem checked334 : row 332 (exAt 334) = true := rfl
theorem checked335 : row 333 (exAt 335) = true := rfl
theorem checked336 : row 334 (exAt 336) = true := rfl
theorem checked337 : row 335 (exAt 337) = true := rfl
theorem checked338 : row 336 (exAt 338) = true := rfl
theorem checked339 : row 337 (exAt 339) = true := rfl

theorem block320 (n : ℕ) (h1 : 320 ≤ n) (h2 : n < 340) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked320
  · exact checked321
  · exact checked322
  · exact checked323
  · exact checked324
  · exact checked325
  · exact checked326
  · exact checked327
  · exact checked328
  · exact checked329
  · exact checked330
  · exact checked331
  · exact checked332
  · exact checked333
  · exact checked334
  · exact checked335
  · exact checked336
  · exact checked337
  · exact checked338
  · exact checked339

end FangHuang.Fast

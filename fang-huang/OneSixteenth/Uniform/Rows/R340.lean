module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 340 through 359. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked340 : row 338 (exAt 340) = true := rfl
theorem checked341 : row 339 (exAt 341) = true := rfl
theorem checked342 : row 340 (exAt 342) = true := rfl
theorem checked343 : row 341 (exAt 343) = true := rfl
theorem checked344 : row 342 (exAt 344) = true := rfl
theorem checked345 : row 343 (exAt 345) = true := rfl
theorem checked346 : row 344 (exAt 346) = true := rfl
theorem checked347 : row 345 (exAt 347) = true := rfl
theorem checked348 : row 346 (exAt 348) = true := rfl
theorem checked349 : row 347 (exAt 349) = true := rfl
theorem checked350 : row 348 (exAt 350) = true := rfl
theorem checked351 : row 349 (exAt 351) = true := rfl
theorem checked352 : row 350 (exAt 352) = true := rfl
theorem checked353 : row 351 (exAt 353) = true := rfl
theorem checked354 : row 352 (exAt 354) = true := rfl
theorem checked355 : row 353 (exAt 355) = true := rfl
theorem checked356 : row 354 (exAt 356) = true := rfl
theorem checked357 : row 355 (exAt 357) = true := rfl
theorem checked358 : row 356 (exAt 358) = true := rfl
theorem checked359 : row 357 (exAt 359) = true := rfl

theorem block340 (n : ℕ) (h1 : 340 ≤ n) (h2 : n < 360) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked340
  · exact checked341
  · exact checked342
  · exact checked343
  · exact checked344
  · exact checked345
  · exact checked346
  · exact checked347
  · exact checked348
  · exact checked349
  · exact checked350
  · exact checked351
  · exact checked352
  · exact checked353
  · exact checked354
  · exact checked355
  · exact checked356
  · exact checked357
  · exact checked358
  · exact checked359

end FangHuang.Fast

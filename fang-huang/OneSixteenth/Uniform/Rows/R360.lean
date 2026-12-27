module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 360 through 379. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked360 : row 358 (exAt 360) = true := rfl
theorem checked361 : row 359 (exAt 361) = true := rfl
theorem checked362 : row 360 (exAt 362) = true := rfl
theorem checked363 : row 361 (exAt 363) = true := rfl
theorem checked364 : row 362 (exAt 364) = true := rfl
theorem checked365 : row 363 (exAt 365) = true := rfl
theorem checked366 : row 364 (exAt 366) = true := rfl
theorem checked367 : row 365 (exAt 367) = true := rfl
theorem checked368 : row 366 (exAt 368) = true := rfl
theorem checked369 : row 367 (exAt 369) = true := rfl
theorem checked370 : row 368 (exAt 370) = true := rfl
theorem checked371 : row 369 (exAt 371) = true := rfl
theorem checked372 : row 370 (exAt 372) = true := rfl
theorem checked373 : row 371 (exAt 373) = true := rfl
theorem checked374 : row 372 (exAt 374) = true := rfl
theorem checked375 : row 373 (exAt 375) = true := rfl
theorem checked376 : row 374 (exAt 376) = true := rfl
theorem checked377 : row 375 (exAt 377) = true := rfl
theorem checked378 : row 376 (exAt 378) = true := rfl
theorem checked379 : row 377 (exAt 379) = true := rfl

theorem block360 (n : ℕ) (h1 : 360 ≤ n) (h2 : n < 380) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked360
  · exact checked361
  · exact checked362
  · exact checked363
  · exact checked364
  · exact checked365
  · exact checked366
  · exact checked367
  · exact checked368
  · exact checked369
  · exact checked370
  · exact checked371
  · exact checked372
  · exact checked373
  · exact checked374
  · exact checked375
  · exact checked376
  · exact checked377
  · exact checked378
  · exact checked379

end FangHuang.Fast

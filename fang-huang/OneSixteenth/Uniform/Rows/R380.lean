module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 380 through 399. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked380 : row 378 (exAt 380) = true := rfl
theorem checked381 : row 379 (exAt 381) = true := rfl
theorem checked382 : row 380 (exAt 382) = true := rfl
theorem checked383 : row 381 (exAt 383) = true := rfl
theorem checked384 : row 382 (exAt 384) = true := rfl
theorem checked385 : row 383 (exAt 385) = true := rfl
theorem checked386 : row 384 (exAt 386) = true := rfl
theorem checked387 : row 385 (exAt 387) = true := rfl
theorem checked388 : row 386 (exAt 388) = true := rfl
theorem checked389 : row 387 (exAt 389) = true := rfl
theorem checked390 : row 388 (exAt 390) = true := rfl
theorem checked391 : row 389 (exAt 391) = true := rfl
theorem checked392 : row 390 (exAt 392) = true := rfl
theorem checked393 : row 391 (exAt 393) = true := rfl
theorem checked394 : row 392 (exAt 394) = true := rfl
theorem checked395 : row 393 (exAt 395) = true := rfl
theorem checked396 : row 394 (exAt 396) = true := rfl
theorem checked397 : row 395 (exAt 397) = true := rfl
theorem checked398 : row 396 (exAt 398) = true := rfl
theorem checked399 : row 397 (exAt 399) = true := rfl

theorem block380 (n : ℕ) (h1 : 380 ≤ n) (h2 : n < 400) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked380
  · exact checked381
  · exact checked382
  · exact checked383
  · exact checked384
  · exact checked385
  · exact checked386
  · exact checked387
  · exact checked388
  · exact checked389
  · exact checked390
  · exact checked391
  · exact checked392
  · exact checked393
  · exact checked394
  · exact checked395
  · exact checked396
  · exact checked397
  · exact checked398
  · exact checked399

end FangHuang.Fast

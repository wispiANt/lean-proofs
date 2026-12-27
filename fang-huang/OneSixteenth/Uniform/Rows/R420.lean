module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 420 through 439. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked420 : row 418 (exAt 420) = true := rfl
theorem checked421 : row 419 (exAt 421) = true := rfl
theorem checked422 : row 420 (exAt 422) = true := rfl
theorem checked423 : row 421 (exAt 423) = true := rfl
theorem checked424 : row 422 (exAt 424) = true := rfl
theorem checked425 : row 423 (exAt 425) = true := rfl
theorem checked426 : row 424 (exAt 426) = true := rfl
theorem checked427 : row 425 (exAt 427) = true := rfl
theorem checked428 : row 426 (exAt 428) = true := rfl
theorem checked429 : row 427 (exAt 429) = true := rfl
theorem checked430 : row 428 (exAt 430) = true := rfl
theorem checked431 : row 429 (exAt 431) = true := rfl
theorem checked432 : row 430 (exAt 432) = true := rfl
theorem checked433 : row 431 (exAt 433) = true := rfl
theorem checked434 : row 432 (exAt 434) = true := rfl
theorem checked435 : row 433 (exAt 435) = true := rfl
theorem checked436 : row 434 (exAt 436) = true := rfl
theorem checked437 : row 435 (exAt 437) = true := rfl
theorem checked438 : row 436 (exAt 438) = true := rfl
theorem checked439 : row 437 (exAt 439) = true := rfl

theorem block420 (n : ℕ) (h1 : 420 ≤ n) (h2 : n < 440) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked420
  · exact checked421
  · exact checked422
  · exact checked423
  · exact checked424
  · exact checked425
  · exact checked426
  · exact checked427
  · exact checked428
  · exact checked429
  · exact checked430
  · exact checked431
  · exact checked432
  · exact checked433
  · exact checked434
  · exact checked435
  · exact checked436
  · exact checked437
  · exact checked438
  · exact checked439

end FangHuang.Fast

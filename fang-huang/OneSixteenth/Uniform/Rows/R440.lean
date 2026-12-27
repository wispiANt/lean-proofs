module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 440 through 459. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked440 : row 438 (exAt 440) = true := rfl
theorem checked441 : row 439 (exAt 441) = true := rfl
theorem checked442 : row 440 (exAt 442) = true := rfl
theorem checked443 : row 441 (exAt 443) = true := rfl
theorem checked444 : row 442 (exAt 444) = true := rfl
theorem checked445 : row 443 (exAt 445) = true := rfl
theorem checked446 : row 444 (exAt 446) = true := rfl
theorem checked447 : row 445 (exAt 447) = true := rfl
theorem checked448 : row 446 (exAt 448) = true := rfl
theorem checked449 : row 447 (exAt 449) = true := rfl
theorem checked450 : row 448 (exAt 450) = true := rfl
theorem checked451 : row 449 (exAt 451) = true := rfl
theorem checked452 : row 450 (exAt 452) = true := rfl
theorem checked453 : row 451 (exAt 453) = true := rfl
theorem checked454 : row 452 (exAt 454) = true := rfl
theorem checked455 : row 453 (exAt 455) = true := rfl
theorem checked456 : row 454 (exAt 456) = true := rfl
theorem checked457 : row 455 (exAt 457) = true := rfl
theorem checked458 : row 456 (exAt 458) = true := rfl
theorem checked459 : row 457 (exAt 459) = true := rfl

theorem block440 (n : ℕ) (h1 : 440 ≤ n) (h2 : n < 460) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked440
  · exact checked441
  · exact checked442
  · exact checked443
  · exact checked444
  · exact checked445
  · exact checked446
  · exact checked447
  · exact checked448
  · exact checked449
  · exact checked450
  · exact checked451
  · exact checked452
  · exact checked453
  · exact checked454
  · exact checked455
  · exact checked456
  · exact checked457
  · exact checked458
  · exact checked459

end FangHuang.Fast

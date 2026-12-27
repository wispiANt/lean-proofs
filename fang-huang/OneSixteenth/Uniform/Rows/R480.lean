module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 480 through 499. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked480 : row 478 (exAt 480) = true := rfl
theorem checked481 : row 479 (exAt 481) = true := rfl
theorem checked482 : row 480 (exAt 482) = true := rfl
theorem checked483 : row 481 (exAt 483) = true := rfl
theorem checked484 : row 482 (exAt 484) = true := rfl
theorem checked485 : row 483 (exAt 485) = true := rfl
theorem checked486 : row 484 (exAt 486) = true := rfl
theorem checked487 : row 485 (exAt 487) = true := rfl
theorem checked488 : row 486 (exAt 488) = true := rfl
theorem checked489 : row 487 (exAt 489) = true := rfl
theorem checked490 : row 488 (exAt 490) = true := rfl
theorem checked491 : row 489 (exAt 491) = true := rfl
theorem checked492 : row 490 (exAt 492) = true := rfl
theorem checked493 : row 491 (exAt 493) = true := rfl
theorem checked494 : row 492 (exAt 494) = true := rfl
theorem checked495 : row 493 (exAt 495) = true := rfl
theorem checked496 : row 494 (exAt 496) = true := rfl
theorem checked497 : row 495 (exAt 497) = true := rfl
theorem checked498 : row 496 (exAt 498) = true := rfl
theorem checked499 : row 497 (exAt 499) = true := rfl

theorem block480 (n : ℕ) (h1 : 480 ≤ n) (h2 : n < 500) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked480
  · exact checked481
  · exact checked482
  · exact checked483
  · exact checked484
  · exact checked485
  · exact checked486
  · exact checked487
  · exact checked488
  · exact checked489
  · exact checked490
  · exact checked491
  · exact checked492
  · exact checked493
  · exact checked494
  · exact checked495
  · exact checked496
  · exact checked497
  · exact checked498
  · exact checked499

end FangHuang.Fast

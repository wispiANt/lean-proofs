module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 460 through 479. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked460 : row 458 (exAt 460) = true := rfl
theorem checked461 : row 459 (exAt 461) = true := rfl
theorem checked462 : row 460 (exAt 462) = true := rfl
theorem checked463 : row 461 (exAt 463) = true := rfl
theorem checked464 : row 462 (exAt 464) = true := rfl
theorem checked465 : row 463 (exAt 465) = true := rfl
theorem checked466 : row 464 (exAt 466) = true := rfl
theorem checked467 : row 465 (exAt 467) = true := rfl
theorem checked468 : row 466 (exAt 468) = true := rfl
theorem checked469 : row 467 (exAt 469) = true := rfl
theorem checked470 : row 468 (exAt 470) = true := rfl
theorem checked471 : row 469 (exAt 471) = true := rfl
theorem checked472 : row 470 (exAt 472) = true := rfl
theorem checked473 : row 471 (exAt 473) = true := rfl
theorem checked474 : row 472 (exAt 474) = true := rfl
theorem checked475 : row 473 (exAt 475) = true := rfl
theorem checked476 : row 474 (exAt 476) = true := rfl
theorem checked477 : row 475 (exAt 477) = true := rfl
theorem checked478 : row 476 (exAt 478) = true := rfl
theorem checked479 : row 477 (exAt 479) = true := rfl

theorem block460 (n : ℕ) (h1 : 460 ≤ n) (h2 : n < 480) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked460
  · exact checked461
  · exact checked462
  · exact checked463
  · exact checked464
  · exact checked465
  · exact checked466
  · exact checked467
  · exact checked468
  · exact checked469
  · exact checked470
  · exact checked471
  · exact checked472
  · exact checked473
  · exact checked474
  · exact checked475
  · exact checked476
  · exact checked477
  · exact checked478
  · exact checked479

end FangHuang.Fast

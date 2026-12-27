module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 400 through 419. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked400 : row 398 (exAt 400) = true := rfl
theorem checked401 : row 399 (exAt 401) = true := rfl
theorem checked402 : row 400 (exAt 402) = true := rfl
theorem checked403 : row 401 (exAt 403) = true := rfl
theorem checked404 : row 402 (exAt 404) = true := rfl
theorem checked405 : row 403 (exAt 405) = true := rfl
theorem checked406 : row 404 (exAt 406) = true := rfl
theorem checked407 : row 405 (exAt 407) = true := rfl
theorem checked408 : row 406 (exAt 408) = true := rfl
theorem checked409 : row 407 (exAt 409) = true := rfl
theorem checked410 : row 408 (exAt 410) = true := rfl
theorem checked411 : row 409 (exAt 411) = true := rfl
theorem checked412 : row 410 (exAt 412) = true := rfl
theorem checked413 : row 411 (exAt 413) = true := rfl
theorem checked414 : row 412 (exAt 414) = true := rfl
theorem checked415 : row 413 (exAt 415) = true := rfl
theorem checked416 : row 414 (exAt 416) = true := rfl
theorem checked417 : row 415 (exAt 417) = true := rfl
theorem checked418 : row 416 (exAt 418) = true := rfl
theorem checked419 : row 417 (exAt 419) = true := rfl

theorem block400 (n : ℕ) (h1 : 400 ≤ n) (h2 : n < 420) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked400
  · exact checked401
  · exact checked402
  · exact checked403
  · exact checked404
  · exact checked405
  · exact checked406
  · exact checked407
  · exact checked408
  · exact checked409
  · exact checked410
  · exact checked411
  · exact checked412
  · exact checked413
  · exact checked414
  · exact checked415
  · exact checked416
  · exact checked417
  · exact checked418
  · exact checked419

end FangHuang.Fast

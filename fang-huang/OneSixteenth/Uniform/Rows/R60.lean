module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 60 through 79. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked60 : row 58 (exAt 60) = true := rfl
theorem checked61 : row 59 (exAt 61) = true := rfl
theorem checked62 : row 60 (exAt 62) = true := rfl
theorem checked63 : row 61 (exAt 63) = true := rfl
theorem checked64 : row 62 (exAt 64) = true := rfl
theorem checked65 : row 63 (exAt 65) = true := rfl
theorem checked66 : row 64 (exAt 66) = true := rfl
theorem checked67 : row 65 (exAt 67) = true := rfl
theorem checked68 : row 66 (exAt 68) = true := rfl
theorem checked69 : row 67 (exAt 69) = true := rfl
theorem checked70 : row 68 (exAt 70) = true := rfl
theorem checked71 : row 69 (exAt 71) = true := rfl
theorem checked72 : row 70 (exAt 72) = true := rfl
theorem checked73 : row 71 (exAt 73) = true := rfl
theorem checked74 : row 72 (exAt 74) = true := rfl
theorem checked75 : row 73 (exAt 75) = true := rfl
theorem checked76 : row 74 (exAt 76) = true := rfl
theorem checked77 : row 75 (exAt 77) = true := rfl
theorem checked78 : row 76 (exAt 78) = true := rfl
theorem checked79 : row 77 (exAt 79) = true := rfl

theorem block60 (n : ℕ) (h1 : 60 ≤ n) (h2 : n < 80) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79

end FangHuang.Fast

module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 80 through 99. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked80 : row 78 (exAt 80) = true := rfl
theorem checked81 : row 79 (exAt 81) = true := rfl
theorem checked82 : row 80 (exAt 82) = true := rfl
theorem checked83 : row 81 (exAt 83) = true := rfl
theorem checked84 : row 82 (exAt 84) = true := rfl
theorem checked85 : row 83 (exAt 85) = true := rfl
theorem checked86 : row 84 (exAt 86) = true := rfl
theorem checked87 : row 85 (exAt 87) = true := rfl
theorem checked88 : row 86 (exAt 88) = true := rfl
theorem checked89 : row 87 (exAt 89) = true := rfl
theorem checked90 : row 88 (exAt 90) = true := rfl
theorem checked91 : row 89 (exAt 91) = true := rfl
theorem checked92 : row 90 (exAt 92) = true := rfl
theorem checked93 : row 91 (exAt 93) = true := rfl
theorem checked94 : row 92 (exAt 94) = true := rfl
theorem checked95 : row 93 (exAt 95) = true := rfl
theorem checked96 : row 94 (exAt 96) = true := rfl
theorem checked97 : row 95 (exAt 97) = true := rfl
theorem checked98 : row 96 (exAt 98) = true := rfl
theorem checked99 : row 97 (exAt 99) = true := rfl

theorem block80 (n : ℕ) (h1 : 80 ≤ n) (h2 : n < 100) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99

end FangHuang.Fast

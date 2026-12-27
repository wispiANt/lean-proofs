module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 100 through 119. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked100 : row 98 (exAt 100) = true := rfl
theorem checked101 : row 99 (exAt 101) = true := rfl
theorem checked102 : row 100 (exAt 102) = true := rfl
theorem checked103 : row 101 (exAt 103) = true := rfl
theorem checked104 : row 102 (exAt 104) = true := rfl
theorem checked105 : row 103 (exAt 105) = true := rfl
theorem checked106 : row 104 (exAt 106) = true := rfl
theorem checked107 : row 105 (exAt 107) = true := rfl
theorem checked108 : row 106 (exAt 108) = true := rfl
theorem checked109 : row 107 (exAt 109) = true := rfl
theorem checked110 : row 108 (exAt 110) = true := rfl
theorem checked111 : row 109 (exAt 111) = true := rfl
theorem checked112 : row 110 (exAt 112) = true := rfl
theorem checked113 : row 111 (exAt 113) = true := rfl
theorem checked114 : row 112 (exAt 114) = true := rfl
theorem checked115 : row 113 (exAt 115) = true := rfl
theorem checked116 : row 114 (exAt 116) = true := rfl
theorem checked117 : row 115 (exAt 117) = true := rfl
theorem checked118 : row 116 (exAt 118) = true := rfl
theorem checked119 : row 117 (exAt 119) = true := rfl

theorem block100 (n : ℕ) (h1 : 100 ≤ n) (h2 : n < 120) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119

end FangHuang.Fast

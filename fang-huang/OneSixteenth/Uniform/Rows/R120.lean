module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 120 through 139. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked120 : row 118 (exAt 120) = true := rfl
theorem checked121 : row 119 (exAt 121) = true := rfl
theorem checked122 : row 120 (exAt 122) = true := rfl
theorem checked123 : row 121 (exAt 123) = true := rfl
theorem checked124 : row 122 (exAt 124) = true := rfl
theorem checked125 : row 123 (exAt 125) = true := rfl
theorem checked126 : row 124 (exAt 126) = true := rfl
theorem checked127 : row 125 (exAt 127) = true := rfl
theorem checked128 : row 126 (exAt 128) = true := rfl
theorem checked129 : row 127 (exAt 129) = true := rfl
theorem checked130 : row 128 (exAt 130) = true := rfl
theorem checked131 : row 129 (exAt 131) = true := rfl
theorem checked132 : row 130 (exAt 132) = true := rfl
theorem checked133 : row 131 (exAt 133) = true := rfl
theorem checked134 : row 132 (exAt 134) = true := rfl
theorem checked135 : row 133 (exAt 135) = true := rfl
theorem checked136 : row 134 (exAt 136) = true := rfl
theorem checked137 : row 135 (exAt 137) = true := rfl
theorem checked138 : row 136 (exAt 138) = true := rfl
theorem checked139 : row 137 (exAt 139) = true := rfl

theorem block120 (n : ℕ) (h1 : 120 ≤ n) (h2 : n < 140) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131
  · exact checked132
  · exact checked133
  · exact checked134
  · exact checked135
  · exact checked136
  · exact checked137
  · exact checked138
  · exact checked139

end FangHuang.Fast

module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 140 through 159. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked140 : row 138 (exAt 140) = true := rfl
theorem checked141 : row 139 (exAt 141) = true := rfl
theorem checked142 : row 140 (exAt 142) = true := rfl
theorem checked143 : row 141 (exAt 143) = true := rfl
theorem checked144 : row 142 (exAt 144) = true := rfl
theorem checked145 : row 143 (exAt 145) = true := rfl
theorem checked146 : row 144 (exAt 146) = true := rfl
theorem checked147 : row 145 (exAt 147) = true := rfl
theorem checked148 : row 146 (exAt 148) = true := rfl
theorem checked149 : row 147 (exAt 149) = true := rfl
theorem checked150 : row 148 (exAt 150) = true := rfl
theorem checked151 : row 149 (exAt 151) = true := rfl
theorem checked152 : row 150 (exAt 152) = true := rfl
theorem checked153 : row 151 (exAt 153) = true := rfl
theorem checked154 : row 152 (exAt 154) = true := rfl
theorem checked155 : row 153 (exAt 155) = true := rfl
theorem checked156 : row 154 (exAt 156) = true := rfl
theorem checked157 : row 155 (exAt 157) = true := rfl
theorem checked158 : row 156 (exAt 158) = true := rfl
theorem checked159 : row 157 (exAt 159) = true := rfl

theorem block140 (n : ℕ) (h1 : 140 ≤ n) (h2 : n < 160) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked140
  · exact checked141
  · exact checked142
  · exact checked143
  · exact checked144
  · exact checked145
  · exact checked146
  · exact checked147
  · exact checked148
  · exact checked149
  · exact checked150
  · exact checked151
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155
  · exact checked156
  · exact checked157
  · exact checked158
  · exact checked159

end FangHuang.Fast

module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 160 through 179. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked160 : row 158 (exAt 160) = true := rfl
theorem checked161 : row 159 (exAt 161) = true := rfl
theorem checked162 : row 160 (exAt 162) = true := rfl
theorem checked163 : row 161 (exAt 163) = true := rfl
theorem checked164 : row 162 (exAt 164) = true := rfl
theorem checked165 : row 163 (exAt 165) = true := rfl
theorem checked166 : row 164 (exAt 166) = true := rfl
theorem checked167 : row 165 (exAt 167) = true := rfl
theorem checked168 : row 166 (exAt 168) = true := rfl
theorem checked169 : row 167 (exAt 169) = true := rfl
theorem checked170 : row 168 (exAt 170) = true := rfl
theorem checked171 : row 169 (exAt 171) = true := rfl
theorem checked172 : row 170 (exAt 172) = true := rfl
theorem checked173 : row 171 (exAt 173) = true := rfl
theorem checked174 : row 172 (exAt 174) = true := rfl
theorem checked175 : row 173 (exAt 175) = true := rfl
theorem checked176 : row 174 (exAt 176) = true := rfl
theorem checked177 : row 175 (exAt 177) = true := rfl
theorem checked178 : row 176 (exAt 178) = true := rfl
theorem checked179 : row 177 (exAt 179) = true := rfl

theorem block160 (n : ℕ) (h1 : 160 ≤ n) (h2 : n < 180) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked160
  · exact checked161
  · exact checked162
  · exact checked163
  · exact checked164
  · exact checked165
  · exact checked166
  · exact checked167
  · exact checked168
  · exact checked169
  · exact checked170
  · exact checked171
  · exact checked172
  · exact checked173
  · exact checked174
  · exact checked175
  · exact checked176
  · exact checked177
  · exact checked178
  · exact checked179

end FangHuang.Fast

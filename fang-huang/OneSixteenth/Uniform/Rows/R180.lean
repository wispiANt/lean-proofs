module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 180 through 199. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked180 : row 178 (exAt 180) = true := rfl
theorem checked181 : row 179 (exAt 181) = true := rfl
theorem checked182 : row 180 (exAt 182) = true := rfl
theorem checked183 : row 181 (exAt 183) = true := rfl
theorem checked184 : row 182 (exAt 184) = true := rfl
theorem checked185 : row 183 (exAt 185) = true := rfl
theorem checked186 : row 184 (exAt 186) = true := rfl
theorem checked187 : row 185 (exAt 187) = true := rfl
theorem checked188 : row 186 (exAt 188) = true := rfl
theorem checked189 : row 187 (exAt 189) = true := rfl
theorem checked190 : row 188 (exAt 190) = true := rfl
theorem checked191 : row 189 (exAt 191) = true := rfl
theorem checked192 : row 190 (exAt 192) = true := rfl
theorem checked193 : row 191 (exAt 193) = true := rfl
theorem checked194 : row 192 (exAt 194) = true := rfl
theorem checked195 : row 193 (exAt 195) = true := rfl
theorem checked196 : row 194 (exAt 196) = true := rfl
theorem checked197 : row 195 (exAt 197) = true := rfl
theorem checked198 : row 196 (exAt 198) = true := rfl
theorem checked199 : row 197 (exAt 199) = true := rfl

theorem block180 (n : ℕ) (h1 : 180 ≤ n) (h2 : n < 200) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked180
  · exact checked181
  · exact checked182
  · exact checked183
  · exact checked184
  · exact checked185
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact checked191
  · exact checked192
  · exact checked193
  · exact checked194
  · exact checked195
  · exact checked196
  · exact checked197
  · exact checked198
  · exact checked199

end FangHuang.Fast

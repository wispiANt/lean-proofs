module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 200 through 219. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked200 : row 198 (exAt 200) = true := rfl
theorem checked201 : row 199 (exAt 201) = true := rfl
theorem checked202 : row 200 (exAt 202) = true := rfl
theorem checked203 : row 201 (exAt 203) = true := rfl
theorem checked204 : row 202 (exAt 204) = true := rfl
theorem checked205 : row 203 (exAt 205) = true := rfl
theorem checked206 : row 204 (exAt 206) = true := rfl
theorem checked207 : row 205 (exAt 207) = true := rfl
theorem checked208 : row 206 (exAt 208) = true := rfl
theorem checked209 : row 207 (exAt 209) = true := rfl
theorem checked210 : row 208 (exAt 210) = true := rfl
theorem checked211 : row 209 (exAt 211) = true := rfl
theorem checked212 : row 210 (exAt 212) = true := rfl
theorem checked213 : row 211 (exAt 213) = true := rfl
theorem checked214 : row 212 (exAt 214) = true := rfl
theorem checked215 : row 213 (exAt 215) = true := rfl
theorem checked216 : row 214 (exAt 216) = true := rfl
theorem checked217 : row 215 (exAt 217) = true := rfl
theorem checked218 : row 216 (exAt 218) = true := rfl
theorem checked219 : row 217 (exAt 219) = true := rfl

theorem block200 (n : ℕ) (h1 : 200 ≤ n) (h2 : n < 220) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked200
  · exact checked201
  · exact checked202
  · exact checked203
  · exact checked204
  · exact checked205
  · exact checked206
  · exact checked207
  · exact checked208
  · exact checked209
  · exact checked210
  · exact checked211
  · exact checked212
  · exact checked213
  · exact checked214
  · exact checked215
  · exact checked216
  · exact checked217
  · exact checked218
  · exact checked219

end FangHuang.Fast

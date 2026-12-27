module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 220 through 239. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked220 : row 218 (exAt 220) = true := rfl
theorem checked221 : row 219 (exAt 221) = true := rfl
theorem checked222 : row 220 (exAt 222) = true := rfl
theorem checked223 : row 221 (exAt 223) = true := rfl
theorem checked224 : row 222 (exAt 224) = true := rfl
theorem checked225 : row 223 (exAt 225) = true := rfl
theorem checked226 : row 224 (exAt 226) = true := rfl
theorem checked227 : row 225 (exAt 227) = true := rfl
theorem checked228 : row 226 (exAt 228) = true := rfl
theorem checked229 : row 227 (exAt 229) = true := rfl
theorem checked230 : row 228 (exAt 230) = true := rfl
theorem checked231 : row 229 (exAt 231) = true := rfl
theorem checked232 : row 230 (exAt 232) = true := rfl
theorem checked233 : row 231 (exAt 233) = true := rfl
theorem checked234 : row 232 (exAt 234) = true := rfl
theorem checked235 : row 233 (exAt 235) = true := rfl
theorem checked236 : row 234 (exAt 236) = true := rfl
theorem checked237 : row 235 (exAt 237) = true := rfl
theorem checked238 : row 236 (exAt 238) = true := rfl
theorem checked239 : row 237 (exAt 239) = true := rfl

theorem block220 (n : ℕ) (h1 : 220 ≤ n) (h2 : n < 240) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked220
  · exact checked221
  · exact checked222
  · exact checked223
  · exact checked224
  · exact checked225
  · exact checked226
  · exact checked227
  · exact checked228
  · exact checked229
  · exact checked230
  · exact checked231
  · exact checked232
  · exact checked233
  · exact checked234
  · exact checked235
  · exact checked236
  · exact checked237
  · exact checked238
  · exact checked239

end FangHuang.Fast

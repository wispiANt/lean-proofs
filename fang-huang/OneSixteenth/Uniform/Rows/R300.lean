module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 300 through 319. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked300 : row 298 (exAt 300) = true := rfl
theorem checked301 : row 299 (exAt 301) = true := rfl
theorem checked302 : row 300 (exAt 302) = true := rfl
theorem checked303 : row 301 (exAt 303) = true := rfl
theorem checked304 : row 302 (exAt 304) = true := rfl
theorem checked305 : row 303 (exAt 305) = true := rfl
theorem checked306 : row 304 (exAt 306) = true := rfl
theorem checked307 : row 305 (exAt 307) = true := rfl
theorem checked308 : row 306 (exAt 308) = true := rfl
theorem checked309 : row 307 (exAt 309) = true := rfl
theorem checked310 : row 308 (exAt 310) = true := rfl
theorem checked311 : row 309 (exAt 311) = true := rfl
theorem checked312 : row 310 (exAt 312) = true := rfl
theorem checked313 : row 311 (exAt 313) = true := rfl
theorem checked314 : row 312 (exAt 314) = true := rfl
theorem checked315 : row 313 (exAt 315) = true := rfl
theorem checked316 : row 314 (exAt 316) = true := rfl
theorem checked317 : row 315 (exAt 317) = true := rfl
theorem checked318 : row 316 (exAt 318) = true := rfl
theorem checked319 : row 317 (exAt 319) = true := rfl

theorem block300 (n : ℕ) (h1 : 300 ≤ n) (h2 : n < 320) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked300
  · exact checked301
  · exact checked302
  · exact checked303
  · exact checked304
  · exact checked305
  · exact checked306
  · exact checked307
  · exact checked308
  · exact checked309
  · exact checked310
  · exact checked311
  · exact checked312
  · exact checked313
  · exact checked314
  · exact checked315
  · exact checked316
  · exact checked317
  · exact checked318
  · exact checked319

end FangHuang.Fast

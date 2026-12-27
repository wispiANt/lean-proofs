module
public import OneSixteenth.Uniform.Fast
public import OneSixteenth.Uniform.Leftover2

@[expose] public section

set_option Elab.async false

/-! Exact integer checks for dimensions 280 through 299. -/
namespace FangHuang.Fast

set_option maxRecDepth 100000

theorem checked280 : row 278 (exAt 280) = true := rfl
theorem checked281 : row 279 (exAt 281) = true := rfl
theorem checked282 : row 280 (exAt 282) = true := rfl
theorem checked283 : row 281 (exAt 283) = true := rfl
theorem checked284 : row 282 (exAt 284) = true := rfl
theorem checked285 : row 283 (exAt 285) = true := rfl
theorem checked286 : row 284 (exAt 286) = true := rfl
theorem checked287 : row 285 (exAt 287) = true := rfl
theorem checked288 : row 286 (exAt 288) = true := rfl
theorem checked289 : row 287 (exAt 289) = true := rfl
theorem checked290 : row 288 (exAt 290) = true := rfl
theorem checked291 : row 289 (exAt 291) = true := rfl
theorem checked292 : row 290 (exAt 292) = true := rfl
theorem checked293 : row 291 (exAt 293) = true := rfl
theorem checked294 : row 292 (exAt 294) = true := rfl
theorem checked295 : row 293 (exAt 295) = true := rfl
theorem checked296 : row 294 (exAt 296) = true := rfl
theorem checked297 : row 295 (exAt 297) = true := rfl
theorem checked298 : row 296 (exAt 298) = true := rfl
theorem checked299 : row 297 (exAt 299) = true := rfl

theorem block280 (n : ℕ) (h1 : 280 ≤ n) (h2 : n < 300) :
    row (n-2) (exAt n) = true := by
  interval_cases n
  · exact checked280
  · exact checked281
  · exact checked282
  · exact checked283
  · exact checked284
  · exact checked285
  · exact checked286
  · exact checked287
  · exact checked288
  · exact checked289
  · exact checked290
  · exact checked291
  · exact checked292
  · exact checked293
  · exact checked294
  · exact checked295
  · exact checked296
  · exact checked297
  · exact checked298
  · exact checked299

end FangHuang.Fast

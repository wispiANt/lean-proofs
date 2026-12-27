module
public import OneSixteenth.TrigGap
public import OneSixteenth.Completion

@[expose] public section


/-! Assembly of the first-level bounds and the `split` alternative for families off the local
region. The two branches of the first-level bound are `trig_large_bias` (Completion.lean) and `trig_h1`,
`trig_h1'` (TrigGap.lean). -/
namespace FangHuang

variable {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hd : DownClosed F)
  (hoff : OffLocal F) (i : Fin n) (hmax : ∀ j, coe F {j} ≤ coe F {i})
include hF hd hoff hmax

/-- `h1`: off the local region, `w ≤ 3.98`. -/
theorem h1_offLocal : lev F 1 ≤ 398/100 :=
  trig_h1 F hF hd hoff i hmax (trig_large_bias F hF hd hoff i)

/-- `h1′`: off the local region, with largest bias at least `3/4`, `w ≤ 3.97` (for every `n`). -/
theorem h1'_offLocal (hb : 3/4 ≤ coe F {i}) : lev F 1 ≤ 397/100 :=
  trig_h1' F hF hd hoff i hmax hb (trig_large_bias F hF hd hoff i)

/-- The `split` alternative: off the local region, with largest bias at least `37/100`. -/
theorem farAlt_split (b0 : 37/100 ≤ coe F {i}) : FarAlt n (lev F) :=
  farAlt_of_h1 F hF hd hoff i hmax b0 (h1_offLocal F hF hd hoff i hmax)
    fun _ hb => h1'_offLocal F hF hd hoff i hmax hb

end FangHuang

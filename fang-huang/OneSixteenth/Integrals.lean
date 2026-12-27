module
public import OneSixteenth.Integrals.Thin
public import OneSixteenth.SmallGap.Final2

@[expose] public section

/-! The two integral facts and the small-bias results with them supplied.
The proof uses periodization, integration by parts against `-cot` and Mathlib's cotangent
series `cot_series_rep'`. -/

namespace FangHuang
open SG

theorem SG.sinSqIntegral : SG.SinSqIntegral := SG.Int.sinSqIntegral
theorem SG.thinIntegral' : SG.ThinIntegral' := SG.Int.thinIntegral'

theorem small_gap_final {n : ℕ} (F : Finset (Vertex n))
    (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (hb : ∀ j, coe F {j} ≤ 37/100) :
    lev F 1 + lev F 2 ≤ 10 - 9/250 + tau F / 4 :=
  small_gap'' SG.sinSqIntegral SG.thinIntegral' F hF hd hb

theorem farAlt_small_final {n : ℕ} (F : Finset (Vertex n))
    (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (hoff : OffLocal F)
    (hb : ∀ j, coe F {j} ≤ 37/100) : FarAlt n (lev F) :=
  farAlt_small'' SG.sinSqIntegral SG.thinIntegral' F hF hd hoff hb

end FangHuang

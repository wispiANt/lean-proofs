module
public import OneSixteenth.SmallGap.Final
public import OneSixteenth.SmallGap.Dirichlet

@[expose] public section


/-! The gap bound and the `small` alternative from the analytic facts `SinSqIntegral` (classical)
and `ThinIntegral'` (monotonicity and reduction). Both facts are proved in Integrals.lean. -/
namespace FangHuang
open SG

theorem small_gap'' {n : ℕ} (hA : SinSqIntegral) (hB : ThinIntegral') (F : Finset (Vertex n))
    (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (hb : ∀ j, coe F {j} ≤ 37/100) :
    lev F 1 + lev F 2 ≤ 10 - 9/250 + tau F / 4 :=
  small_gap (absIntegral_of hA) (thinIntegral_of' hB) F hF hd hb

theorem farAlt_small'' {n : ℕ} (hA : SinSqIntegral) (hB : ThinIntegral') (F : Finset (Vertex n))
    (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (hoff : OffLocal F)
    (hb : ∀ j, coe F {j} ≤ 37/100) : FarAlt n (lev F) :=
  farAlt_small' (absIntegral_of hA) (thinIntegral_of' hB) F hF hd hoff hb

end FangHuang

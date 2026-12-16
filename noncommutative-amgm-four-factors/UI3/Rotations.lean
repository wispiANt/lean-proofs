module
public import UI3.Slot

@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

namespace Slot
variable {t : ℝ} (a b c : Slot d K t)
lemma permxyz (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :
    sym a b c f = sym a b c (fun x y z => f x y z) := by
  unfold sym
  ring
lemma permxzy (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :
    sym a b c f = sym a b c (fun x y z => f x z y) := by
  unfold sym
  ring
lemma permyxz (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :
    sym a b c f = sym a b c (fun x y z => f y x z) := by
  unfold sym
  ring
lemma permyzx (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :
    sym a b c f = sym a b c (fun x y z => f y z x) := by
  unfold sym
  ring
lemma permzxy (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :
    sym a b c f = sym a b c (fun x y z => f z x y) := by
  unfold sym
  ring
lemma permzyx (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :
    sym a b c f = sym a b c (fun x y z => f z y x) := by
  unfold sym
  ring
lemma wH0H0H2 : sym a b c (fun x y z => tr (x.h * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.h)))
lemma wH0H0K0 : sym a b c (fun x y z => tr (x.h * (x.h * x.k))) = sym a b c (fun x y z => tr (x.h * (x.k * x.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.h)))
lemma wH0H0K2 : sym a b c (fun x y z => tr (x.h * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.k)))
lemma wH0H0U2 : sym a b c (fun x y z => tr (x.h * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (x.h * y.u))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.u)))
lemma wH0H0V2 : sym a b c (fun x y z => tr (x.h * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (x.h * y.v))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.v)))
lemma wH0H1H0 : sym a b c (fun x y z => tr (x.h * (y.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.h) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * y.h)))
lemma wH0H1H1 : sym a b c (fun x y z => tr (x.h * (y.h * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.h)))
lemma wH0H1K0 : sym a b c (fun x y z => tr (x.h * (y.h * x.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * y.h)))
lemma wH0H1K1 : sym a b c (fun x y z => tr (x.h * (y.h * y.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.h) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.k * x.h)))
lemma wH0H2 : sym a b c (fun x y z => tr (x.h * z.h)) = sym a b c (fun x y z => tr (x.h * y.h)) :=
  permxzy a b c (fun x y z => tr (x.h * z.h))
lemma wH0H2H0 : sym a b c (fun x y z => tr (x.h * (z.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.h) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.h)))
lemma wH0H2H1 : sym a b c (fun x y z => tr (x.h * (z.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.h))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.h * y.h)))
lemma wH0H2H2 : sym a b c (fun x y z => tr (x.h * (z.h * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.h)))
lemma wH0H2K0 : sym a b c (fun x y z => tr (x.h * (z.h * x.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.h * z.h)))
lemma wH0H2K1 : sym a b c (fun x y z => tr (x.h * (z.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.h * z.k))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.h * y.k)))
lemma wH0H2K2 : sym a b c (fun x y z => tr (x.h * (z.h * z.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.h) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.k * x.h)))
lemma wH0H2U0 : sym a b c (fun x y z => tr (x.h * (z.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.h * x.u))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.h * x.u)))
lemma wH0H2V0 : sym a b c (fun x y z => tr (x.h * (z.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.h * x.v))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.h * x.v)))
lemma wH0K0H2 : sym a b c (fun x y z => tr (x.h * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.h))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.k * z.h)))
lemma wH0K0K2 : sym a b c (fun x y z => tr (x.h * (x.k * z.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.k))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.k * z.k)))
lemma wH0K0U2 : sym a b c (fun x y z => tr (x.h * (x.k * z.u))) = sym a b c (fun x y z => tr (x.h * (x.k * y.u))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.k * z.u)))
lemma wH0K0V2 : sym a b c (fun x y z => tr (x.h * (x.k * z.v))) = sym a b c (fun x y z => tr (x.h * (x.k * y.v))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.k * z.v)))
lemma wH0K1H0 : sym a b c (fun x y z => tr (x.h * (y.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * y.k)))
lemma wH0K1H1 : sym a b c (fun x y z => tr (x.h * (y.k * y.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.h * x.h)))
lemma wH0K1H2 : sym a b c (fun x y z => tr (x.h * (y.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.h * y.k)))
lemma wH0K1K0 : sym a b c (fun x y z => tr (x.h * (y.k * x.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.k) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * y.k)))
lemma wH0K2 : sym a b c (fun x y z => tr (x.h * z.k)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  permxzy a b c (fun x y z => tr (x.h * z.k))
lemma wH0K2H0 : sym a b c (fun x y z => tr (x.h * (z.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.k)))
lemma wH0K2H1 : sym a b c (fun x y z => tr (x.h * (z.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.h * z.k)))
lemma wH0K2H2 : sym a b c (fun x y z => tr (x.h * (z.k * z.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.h * x.h)))
lemma wH0K2K0 : sym a b c (fun x y z => tr (x.h * (z.k * x.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.k) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.h * z.k)))
lemma wH0K2K1 : sym a b c (fun x y z => tr (x.h * (z.k * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.k))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.k * y.k)))
lemma wH0K2K2 : sym a b c (fun x y z => tr (x.h * (z.k * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.k))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.k * z.k)))
lemma wH0K2U0 : sym a b c (fun x y z => tr (x.h * (z.k * x.u))) = sym a b c (fun x y z => tr (x.h * (y.k * x.u))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.k * x.u)))
lemma wH0K2V0 : sym a b c (fun x y z => tr (x.h * (z.k * x.v))) = sym a b c (fun x y z => tr (x.h * (y.k * x.v))) :=
  permxzy a b c (fun x y z => tr (x.h * (z.k * x.v)))
lemma wH0U0H0 : sym a b c (fun x y z => tr (x.h * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * x.u)))
lemma wH0U0H1 : sym a b c (fun x y z => tr (x.h * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.h * x.u)))
lemma wH0U0H2 : sym a b c (fun x y z => tr (x.h * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.h * x.u)))
lemma wH0U0K0 : sym a b c (fun x y z => tr (x.h * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (x.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * x.u)))
lemma wH0U0K2 : sym a b c (fun x y z => tr (x.h * (x.u * z.k))) = sym a b c (fun x y z => tr (x.h * (x.u * y.k))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.u * z.k)))
lemma wH0U0U2 : sym a b c (fun x y z => tr (x.h * (x.u * z.u))) = sym a b c (fun x y z => tr (x.h * (x.u * y.u))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.u * z.u)))
lemma wH0U0V2 : sym a b c (fun x y z => tr (x.h * (x.u * z.v))) = sym a b c (fun x y z => tr (x.h * (x.u * y.v))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.u * z.v)))
lemma wH0U2 : sym a b c (fun x y z => tr (x.h * z.u)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  permxzy a b c (fun x y z => tr (x.h * z.u))
lemma wH0V0H0 : sym a b c (fun x y z => tr (x.h * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * x.v)))
lemma wH0V0H1 : sym a b c (fun x y z => tr (x.h * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.h * x.v)))
lemma wH0V0H2 : sym a b c (fun x y z => tr (x.h * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.h * x.v)))
lemma wH0V0K0 : sym a b c (fun x y z => tr (x.h * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (x.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * x.v)))
lemma wH0V0K2 : sym a b c (fun x y z => tr (x.h * (x.v * z.k))) = sym a b c (fun x y z => tr (x.h * (x.v * y.k))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.v * z.k)))
lemma wH0V0U2 : sym a b c (fun x y z => tr (x.h * (x.v * z.u))) = sym a b c (fun x y z => tr (x.h * (x.v * y.u))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.v * z.u)))
lemma wH0V0V2 : sym a b c (fun x y z => tr (x.h * (x.v * z.v))) = sym a b c (fun x y z => tr (x.h * (x.v * y.v))) :=
  permxzy a b c (fun x y z => tr (x.h * (x.v * z.v)))
lemma wH0V2 : sym a b c (fun x y z => tr (x.h * z.v)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  permxzy a b c (fun x y z => tr (x.h * z.v))
lemma wH1 : sym a b c (fun x y z => tr y.h) = sym a b c (fun x y z => tr x.h) :=
  permyxz a b c (fun x y z => tr y.h)
lemma wH1H0 : sym a b c (fun x y z => tr (y.h * x.h)) = sym a b c (fun x y z => tr (x.h * y.h)) :=
  permyxz a b c (fun x y z => tr (y.h * x.h))
lemma wH1H0H0 : sym a b c (fun x y z => tr (y.h * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * y.h)))
lemma wH1H0H1 : sym a b c (fun x y z => tr (y.h * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.h)))
lemma wH1H0H2 : sym a b c (fun x y z => tr (y.h * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.h))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.h * z.h)))
lemma wH1H0U0 : sym a b c (fun x y z => tr (y.h * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.h * x.u)))
lemma wH1H0U1 : sym a b c (fun x y z => tr (y.h * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.h * x.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.h * y.u)))
lemma wH1H0U2 : sym a b c (fun x y z => tr (y.h * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.h * z.u)))
lemma wH1H0V0 : sym a b c (fun x y z => tr (y.h * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.h * x.v)))
lemma wH1H0V1 : sym a b c (fun x y z => tr (y.h * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.h * x.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.h * y.v)))
lemma wH1H0V2 : sym a b c (fun x y z => tr (y.h * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.h * z.v)))
lemma wH1H1 : sym a b c (fun x y z => tr (y.h * y.h)) = sym a b c (fun x y z => tr (x.h * x.h)) :=
  permyxz a b c (fun x y z => tr (y.h * y.h))
lemma wH1H2 : sym a b c (fun x y z => tr (y.h * z.h)) = sym a b c (fun x y z => tr (x.h * y.h)) :=
  permzxy a b c (fun x y z => tr (y.h * z.h))
lemma wH1K0 : sym a b c (fun x y z => tr (y.h * x.k)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  permyxz a b c (fun x y z => tr (y.h * x.k))
lemma wH1K0H0 : sym a b c (fun x y z => tr (y.h * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * y.h)))
lemma wH1K0H1 : sym a b c (fun x y z => tr (y.h * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.k)))
lemma wH1K0H2 : sym a b c (fun x y z => tr (y.h * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _y.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.h * x.k)))
lemma wH1K0U0 : sym a b c (fun x y z => tr (y.h * (x.k * x.u))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.u)))
lemma wH1K0U1 : sym a b c (fun x y z => tr (y.h * (x.k * y.u))) = sym a b c (fun x y z => tr (x.h * (y.k * x.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.k * y.u)))
lemma wH1K0U2 : sym a b c (fun x y z => tr (y.h * (x.k * z.u))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.k * z.u)))
lemma wH1K0V0 : sym a b c (fun x y z => tr (y.h * (x.k * x.v))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.v)))
lemma wH1K0V1 : sym a b c (fun x y z => tr (y.h * (x.k * y.v))) = sym a b c (fun x y z => tr (x.h * (y.k * x.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.k * y.v)))
lemma wH1K0V2 : sym a b c (fun x y z => tr (y.h * (x.k * z.v))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.k * z.v)))
lemma wH1K1 : sym a b c (fun x y z => tr (y.h * y.k)) = sym a b c (fun x y z => tr (x.h * x.k)) :=
  permyxz a b c (fun x y z => tr (y.h * y.k))
lemma wH1K2 : sym a b c (fun x y z => tr (y.h * z.k)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  permzxy a b c (fun x y z => tr (y.h * z.k))
lemma wH1U0 : sym a b c (fun x y z => tr (y.h * x.u)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  permyxz a b c (fun x y z => tr (y.h * x.u))
lemma wH1U0H0 : sym a b c (fun x y z => tr (y.h * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * x.u)))
lemma wH1U0H1 : sym a b c (fun x y z => tr (y.h * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.u)))
lemma wH1U0H2 : sym a b c (fun x y z => tr (y.h * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _y.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.h * x.u)))
lemma wH1U0K0 : sym a b c (fun x y z => tr (y.h * (x.u * x.k))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.k)))
lemma wH1U0K1 : sym a b c (fun x y z => tr (y.h * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.h * x.u)))
lemma wH1U0K2 : sym a b c (fun x y z => tr (y.h * (x.u * z.k))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * z.k)))
lemma wH1U0U0 : sym a b c (fun x y z => tr (y.h * (x.u * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.u)))
lemma wH1U0U1 : sym a b c (fun x y z => tr (y.h * (x.u * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * x.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * y.u)))
lemma wH1U0U2 : sym a b c (fun x y z => tr (y.h * (x.u * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * z.u)))
lemma wH1U0V0 : sym a b c (fun x y z => tr (y.h * (x.u * x.v))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.v)))
lemma wH1U0V1 : sym a b c (fun x y z => tr (y.h * (x.u * y.v))) = sym a b c (fun x y z => tr (x.h * (y.u * x.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * y.v)))
lemma wH1U0V2 : sym a b c (fun x y z => tr (y.h * (x.u * z.v))) = sym a b c (fun x y z => tr (x.h * (y.u * z.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.u * z.v)))
lemma wH1U1 : sym a b c (fun x y z => tr (y.h * y.u)) = sym a b c (fun x y z => tr (x.h * x.u)) :=
  permyxz a b c (fun x y z => tr (y.h * y.u))
lemma wH1U2 : sym a b c (fun x y z => tr (y.h * z.u)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  permzxy a b c (fun x y z => tr (y.h * z.u))
lemma wH1V0 : sym a b c (fun x y z => tr (y.h * x.v)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  permyxz a b c (fun x y z => tr (y.h * x.v))
lemma wH1V0H0 : sym a b c (fun x y z => tr (y.h * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * x.v)))
lemma wH1V0H1 : sym a b c (fun x y z => tr (y.h * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.v)))
lemma wH1V0H2 : sym a b c (fun x y z => tr (y.h * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _y.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.h * x.v)))
lemma wH1V0K0 : sym a b c (fun x y z => tr (y.h * (x.v * x.k))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.k)))
lemma wH1V0K1 : sym a b c (fun x y z => tr (y.h * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.h * x.v)))
lemma wH1V0K2 : sym a b c (fun x y z => tr (y.h * (x.v * z.k))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * z.k)))
lemma wH1V0U0 : sym a b c (fun x y z => tr (y.h * (x.v * x.u))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.u)))
lemma wH1V0U1 : sym a b c (fun x y z => tr (y.h * (x.v * y.u))) = sym a b c (fun x y z => tr (x.h * (y.v * x.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * y.u)))
lemma wH1V0U2 : sym a b c (fun x y z => tr (y.h * (x.v * z.u))) = sym a b c (fun x y z => tr (x.h * (y.v * z.u))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * z.u)))
lemma wH1V0V0 : sym a b c (fun x y z => tr (y.h * (x.v * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.v)))
lemma wH1V0V1 : sym a b c (fun x y z => tr (y.h * (x.v * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * x.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * y.v)))
lemma wH1V0V2 : sym a b c (fun x y z => tr (y.h * (x.v * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.v))) :=
  permyxz a b c (fun x y z => tr (y.h * (x.v * z.v)))
lemma wH1V1 : sym a b c (fun x y z => tr (y.h * y.v)) = sym a b c (fun x y z => tr (x.h * x.v)) :=
  permyxz a b c (fun x y z => tr (y.h * y.v))
lemma wH1V2 : sym a b c (fun x y z => tr (y.h * z.v)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  permzxy a b c (fun x y z => tr (y.h * z.v))
lemma wH2 : sym a b c (fun x y z => tr z.h) = sym a b c (fun x y z => tr x.h) :=
  permyzx a b c (fun x y z => tr z.h)
lemma wH2H0 : sym a b c (fun x y z => tr (z.h * x.h)) = sym a b c (fun x y z => tr (x.h * y.h)) :=
  permyzx a b c (fun x y z => tr (z.h * x.h))
lemma wH2H0H0 : sym a b c (fun x y z => tr (z.h * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.h)))
lemma wH2H0H1 : sym a b c (fun x y z => tr (z.h * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.h))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.h * y.h)))
lemma wH2H0H2 : sym a b c (fun x y z => tr (z.h * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.h)))
lemma wH2H0U0 : sym a b c (fun x y z => tr (z.h * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.h * x.u)))
lemma wH2H0U1 : sym a b c (fun x y z => tr (z.h * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.h * y.u)))
lemma wH2H0U2 : sym a b c (fun x y z => tr (z.h * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.h * x.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.h * z.u)))
lemma wH2H0V0 : sym a b c (fun x y z => tr (z.h * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.h * x.v)))
lemma wH2H0V1 : sym a b c (fun x y z => tr (z.h * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.h * y.v)))
lemma wH2H0V2 : sym a b c (fun x y z => tr (z.h * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.h * x.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.h * z.v)))
lemma wH2H1 : sym a b c (fun x y z => tr (z.h * y.h)) = sym a b c (fun x y z => tr (x.h * y.h)) :=
  permzyx a b c (fun x y z => tr (z.h * y.h))
lemma wH2H2 : sym a b c (fun x y z => tr (z.h * z.h)) = sym a b c (fun x y z => tr (x.h * x.h)) :=
  permyzx a b c (fun x y z => tr (z.h * z.h))
lemma wH2K0 : sym a b c (fun x y z => tr (z.h * x.k)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  permyzx a b c (fun x y z => tr (z.h * x.k))
lemma wH2K0H0 : sym a b c (fun x y z => tr (z.h * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.h * z.h)))
lemma wH2K0H1 : sym a b c (fun x y z => tr (z.h * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _z.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.h * x.k)))
lemma wH2K0H2 : sym a b c (fun x y z => tr (z.h * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.k)))
lemma wH2K0U0 : sym a b c (fun x y z => tr (z.h * (x.k * x.u))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.u)))
lemma wH2K0U1 : sym a b c (fun x y z => tr (z.h * (x.k * y.u))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.k * y.u)))
lemma wH2K0U2 : sym a b c (fun x y z => tr (z.h * (x.k * z.u))) = sym a b c (fun x y z => tr (x.h * (y.k * x.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.k * z.u)))
lemma wH2K0V0 : sym a b c (fun x y z => tr (z.h * (x.k * x.v))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.v)))
lemma wH2K0V1 : sym a b c (fun x y z => tr (z.h * (x.k * y.v))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.k * y.v)))
lemma wH2K0V2 : sym a b c (fun x y z => tr (z.h * (x.k * z.v))) = sym a b c (fun x y z => tr (x.h * (y.k * x.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.k * z.v)))
lemma wH2K1 : sym a b c (fun x y z => tr (z.h * y.k)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  permzyx a b c (fun x y z => tr (z.h * y.k))
lemma wH2K2 : sym a b c (fun x y z => tr (z.h * z.k)) = sym a b c (fun x y z => tr (x.h * x.k)) :=
  permyzx a b c (fun x y z => tr (z.h * z.k))
lemma wH2U0 : sym a b c (fun x y z => tr (z.h * x.u)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  permyzx a b c (fun x y z => tr (z.h * x.u))
lemma wH2U0H0 : sym a b c (fun x y z => tr (z.h * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * x.u)))
lemma wH2U0H1 : sym a b c (fun x y z => tr (z.h * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _z.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.h * x.u)))
lemma wH2U0H2 : sym a b c (fun x y z => tr (z.h * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.u)))
lemma wH2U0K0 : sym a b c (fun x y z => tr (z.h * (x.u * x.k))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.k)))
lemma wH2U0K1 : sym a b c (fun x y z => tr (z.h * (x.u * y.k))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * y.k)))
lemma wH2U0K2 : sym a b c (fun x y z => tr (z.h * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.h * x.u)))
lemma wH2U0U0 : sym a b c (fun x y z => tr (z.h * (x.u * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.u)))
lemma wH2U0U1 : sym a b c (fun x y z => tr (z.h * (x.u * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * y.u)))
lemma wH2U0U2 : sym a b c (fun x y z => tr (z.h * (x.u * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * x.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * z.u)))
lemma wH2U0V0 : sym a b c (fun x y z => tr (z.h * (x.u * x.v))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.v)))
lemma wH2U0V1 : sym a b c (fun x y z => tr (z.h * (x.u * y.v))) = sym a b c (fun x y z => tr (x.h * (y.u * z.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * y.v)))
lemma wH2U0V2 : sym a b c (fun x y z => tr (z.h * (x.u * z.v))) = sym a b c (fun x y z => tr (x.h * (y.u * x.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.u * z.v)))
lemma wH2U1 : sym a b c (fun x y z => tr (z.h * y.u)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  permzyx a b c (fun x y z => tr (z.h * y.u))
lemma wH2U2 : sym a b c (fun x y z => tr (z.h * z.u)) = sym a b c (fun x y z => tr (x.h * x.u)) :=
  permyzx a b c (fun x y z => tr (z.h * z.u))
lemma wH2V0 : sym a b c (fun x y z => tr (z.h * x.v)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  permyzx a b c (fun x y z => tr (z.h * x.v))
lemma wH2V0H0 : sym a b c (fun x y z => tr (z.h * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * x.v)))
lemma wH2V0H1 : sym a b c (fun x y z => tr (z.h * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _z.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.h * x.v)))
lemma wH2V0H2 : sym a b c (fun x y z => tr (z.h * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.v)))
lemma wH2V0K0 : sym a b c (fun x y z => tr (z.h * (x.v * x.k))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.k)))
lemma wH2V0K1 : sym a b c (fun x y z => tr (z.h * (x.v * y.k))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * y.k)))
lemma wH2V0K2 : sym a b c (fun x y z => tr (z.h * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.h * x.v)))
lemma wH2V0U0 : sym a b c (fun x y z => tr (z.h * (x.v * x.u))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.u)))
lemma wH2V0U1 : sym a b c (fun x y z => tr (z.h * (x.v * y.u))) = sym a b c (fun x y z => tr (x.h * (y.v * z.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * y.u)))
lemma wH2V0U2 : sym a b c (fun x y z => tr (z.h * (x.v * z.u))) = sym a b c (fun x y z => tr (x.h * (y.v * x.u))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * z.u)))
lemma wH2V0V0 : sym a b c (fun x y z => tr (z.h * (x.v * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.v)))
lemma wH2V0V1 : sym a b c (fun x y z => tr (z.h * (x.v * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * y.v)))
lemma wH2V0V2 : sym a b c (fun x y z => tr (z.h * (x.v * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * x.v))) :=
  permyzx a b c (fun x y z => tr (z.h * (x.v * z.v)))
lemma wH2V1 : sym a b c (fun x y z => tr (z.h * y.v)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  permzyx a b c (fun x y z => tr (z.h * y.v))
lemma wH2V2 : sym a b c (fun x y z => tr (z.h * z.v)) = sym a b c (fun x y z => tr (x.h * x.v)) :=
  permyzx a b c (fun x y z => tr (z.h * z.v))
lemma wK0H0 : sym a b c (fun x y z => tr (x.k * x.h)) = sym a b c (fun x y z => tr (x.h * x.k)) :=
  (sym_cyc a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * x.k))
lemma wK0H0H0 : sym a b c (fun x y z => tr (x.k * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * x.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.h)))
lemma wK0H0H2 : sym a b c (fun x y z => tr (x.k * (x.h * z.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.h))) :=
  permxzy a b c (fun x y z => tr (x.k * (x.h * z.h)))
lemma wK0H0K0 : sym a b c (fun x y z => tr (x.k * (x.h * x.k))) = sym a b c (fun x y z => tr (x.h * (x.k * x.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.k)))
lemma wK0H0K2 : sym a b c (fun x y z => tr (x.k * (x.h * z.k))) = sym a b c (fun x y z => tr (x.k * (x.h * y.k))) :=
  permxzy a b c (fun x y z => tr (x.k * (x.h * z.k)))
lemma wK0H1 : sym a b c (fun x y z => tr (x.k * y.h)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  (sym_cyc a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * x.k))
lemma wK0H1H0 : sym a b c (fun x y z => tr (x.k * (y.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * y.h)))
lemma wK0H1H1 : sym a b c (fun x y z => tr (x.k * (y.h * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.k)))
lemma wK0H1H2 : sym a b c (fun x y z => tr (x.k * (y.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _z.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.h * x.k)))
lemma wK0H1K0 : sym a b c (fun x y z => tr (x.k * (y.h * x.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.k)))
lemma wK0H1K1 : sym a b c (fun x y z => tr (x.k * (y.h * y.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.k * x.k)))
lemma wK0H1K2 : sym a b c (fun x y z => tr (x.k * (y.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.k * x.k)))
lemma wK0H1U0 : sym a b c (fun x y z => tr (x.k * (y.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.k)))
lemma wK0H1V0 : sym a b c (fun x y z => tr (x.k * (y.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.k)))
lemma wK0H2 : sym a b c (fun x y z => tr (x.k * z.h)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  (sym_cyc a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * x.k))
lemma wK0H2H0 : sym a b c (fun x y z => tr (x.k * (z.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.h))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.h) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.k * z.h)))
lemma wK0H2H1 : sym a b c (fun x y z => tr (x.k * (z.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _y.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.h * x.k)))
lemma wK0H2H2 : sym a b c (fun x y z => tr (x.k * (z.h * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.k)))
lemma wK0H2K0 : sym a b c (fun x y z => tr (x.k * (z.h * x.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.k)))
lemma wK0H2K1 : sym a b c (fun x y z => tr (x.k * (z.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.k * x.k)))
lemma wK0H2K2 : sym a b c (fun x y z => tr (x.k * (z.h * z.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.k * x.k)))
lemma wK0H2U0 : sym a b c (fun x y z => tr (x.k * (z.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.k)))
lemma wK0H2V0 : sym a b c (fun x y z => tr (x.k * (z.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.k)))
lemma wK0K0H0 : sym a b c (fun x y z => tr (x.k * (x.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * x.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.k)))
lemma wK0K0H1 : sym a b c (fun x y z => tr (x.k * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.k)))
lemma wK0K0H2 : sym a b c (fun x y z => tr (x.k * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.k)))
lemma wK0K0K2 : sym a b c (fun x y z => tr (x.k * (x.k * z.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.k))) :=
  permxzy a b c (fun x y z => tr (x.k * (x.k * z.k)))
lemma wK0K1H0 : sym a b c (fun x y z => tr (x.k * (y.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * y.k)))
lemma wK0K1H1 : sym a b c (fun x y z => tr (x.k * (y.k * y.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.h * x.k)))
lemma wK0K1H2 : sym a b c (fun x y z => tr (x.k * (y.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.k * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.k * y.k)))
lemma wK0K1K0 : sym a b c (fun x y z => tr (x.k * (y.k * x.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.k) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.k) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.k * y.k)))
lemma wK0K1K1 : sym a b c (fun x y z => tr (x.k * (y.k * y.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.k) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.k * x.k)))
lemma wK0K2 : sym a b c (fun x y z => tr (x.k * z.k)) = sym a b c (fun x y z => tr (x.k * y.k)) :=
  permxzy a b c (fun x y z => tr (x.k * z.k))
lemma wK0K2H0 : sym a b c (fun x y z => tr (x.k * (z.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.k * z.k)))
lemma wK0K2H1 : sym a b c (fun x y z => tr (x.k * (z.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.k * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.k * z.k)))
lemma wK0K2H2 : sym a b c (fun x y z => tr (x.k * (z.k * z.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.h * x.k)))
lemma wK0K2K0 : sym a b c (fun x y z => tr (x.k * (z.k * x.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.k) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.k) (fun _x _y _z => _x.k)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.k * z.k)))
lemma wK0K2K1 : sym a b c (fun x y z => tr (x.k * (z.k * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.k))) :=
  permxzy a b c (fun x y z => tr (x.k * (z.k * y.k)))
lemma wK0K2K2 : sym a b c (fun x y z => tr (x.k * (z.k * z.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.k) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.k * x.k)))
lemma wK0K2U0 : sym a b c (fun x y z => tr (x.k * (z.k * x.u))) = sym a b c (fun x y z => tr (x.k * (y.k * x.u))) :=
  permxzy a b c (fun x y z => tr (x.k * (z.k * x.u)))
lemma wK0K2V0 : sym a b c (fun x y z => tr (x.k * (z.k * x.v))) = sym a b c (fun x y z => tr (x.k * (y.k * x.v))) :=
  permxzy a b c (fun x y z => tr (x.k * (z.k * x.v)))
lemma wK0U0H0 : sym a b c (fun x y z => tr (x.k * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.u)))
lemma wK0U0H1 : sym a b c (fun x y z => tr (x.k * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.u)))
lemma wK0U0H2 : sym a b c (fun x y z => tr (x.k * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.u)))
lemma wK0U0K0 : sym a b c (fun x y z => tr (x.k * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (x.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.k * x.u)))
lemma wK0U0K1 : sym a b c (fun x y z => tr (x.k * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.k * x.u)))
lemma wK0U0K2 : sym a b c (fun x y z => tr (x.k * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.k * x.u)))
lemma wK0U0U2 : sym a b c (fun x y z => tr (x.k * (x.u * z.u))) = sym a b c (fun x y z => tr (x.k * (x.u * y.u))) :=
  permxzy a b c (fun x y z => tr (x.k * (x.u * z.u)))
lemma wK0U0V2 : sym a b c (fun x y z => tr (x.k * (x.u * z.v))) = sym a b c (fun x y z => tr (x.k * (x.u * y.v))) :=
  permxzy a b c (fun x y z => tr (x.k * (x.u * z.v)))
lemma wK0V0H0 : sym a b c (fun x y z => tr (x.k * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (x.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.v)))
lemma wK0V0H1 : sym a b c (fun x y z => tr (x.k * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.v)))
lemma wK0V0H2 : sym a b c (fun x y z => tr (x.k * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.v)))
lemma wK0V0K0 : sym a b c (fun x y z => tr (x.k * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (x.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.k * x.v)))
lemma wK0V0K1 : sym a b c (fun x y z => tr (x.k * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.k * x.v)))
lemma wK0V0K2 : sym a b c (fun x y z => tr (x.k * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.k * x.v)))
lemma wK0V0U2 : sym a b c (fun x y z => tr (x.k * (x.v * z.u))) = sym a b c (fun x y z => tr (x.k * (x.v * y.u))) :=
  permxzy a b c (fun x y z => tr (x.k * (x.v * z.u)))
lemma wK0V0V2 : sym a b c (fun x y z => tr (x.k * (x.v * z.v))) = sym a b c (fun x y z => tr (x.k * (x.v * y.v))) :=
  permxzy a b c (fun x y z => tr (x.k * (x.v * z.v)))
lemma wK1 : sym a b c (fun x y z => tr y.k) = sym a b c (fun x y z => tr x.k) :=
  permyxz a b c (fun x y z => tr y.k)
lemma wK1H0 : sym a b c (fun x y z => tr (y.k * x.h)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  (sym_cyc a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * y.k))
lemma wK1H0H0 : sym a b c (fun x y z => tr (y.k * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * y.k)))
lemma wK1H0K1 : sym a b c (fun x y z => tr (y.k * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * y.k)))
lemma wK1H0K2 : sym a b c (fun x y z => tr (y.k * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * y.k)))
lemma wK1H0U0 : sym a b c (fun x y z => tr (y.k * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * y.k)))
lemma wK1H0U1 : sym a b c (fun x y z => tr (y.k * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * y.k)))
lemma wK1H0U2 : sym a b c (fun x y z => tr (y.k * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * y.k)))
lemma wK1H0V1 : sym a b c (fun x y z => tr (y.k * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * y.k)))
lemma wK1H0V2 : sym a b c (fun x y z => tr (y.k * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * y.k)))
lemma wK1H1 : sym a b c (fun x y z => tr (y.k * y.h)) = sym a b c (fun x y z => tr (x.h * x.k)) :=
  (sym_cyc a b c (fun _x _y _z => _y.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * y.k))
lemma wK1H2 : sym a b c (fun x y z => tr (y.k * z.h)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  (sym_cyc a b c (fun _x _y _z => _y.k) (fun _x _y _z => _z.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * y.k))
lemma wK1K0 : sym a b c (fun x y z => tr (y.k * x.k)) = sym a b c (fun x y z => tr (x.k * y.k)) :=
  permyxz a b c (fun x y z => tr (y.k * x.k))
lemma wK1K1 : sym a b c (fun x y z => tr (y.k * y.k)) = sym a b c (fun x y z => tr (x.k * x.k)) :=
  permyxz a b c (fun x y z => tr (y.k * y.k))
lemma wK1K2 : sym a b c (fun x y z => tr (y.k * z.k)) = sym a b c (fun x y z => tr (x.k * y.k)) :=
  permzxy a b c (fun x y z => tr (y.k * z.k))
lemma wK1U0 : sym a b c (fun x y z => tr (y.k * x.u)) = sym a b c (fun x y z => tr (x.k * y.u)) :=
  permyxz a b c (fun x y z => tr (y.k * x.u))
lemma wK1U0H0 : sym a b c (fun x y z => tr (y.k * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * x.u)))
lemma wK1U0H1 : sym a b c (fun x y z => tr (y.k * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.k * x.u)))
lemma wK1U0H2 : sym a b c (fun x y z => tr (y.k * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.k * x.u)))
lemma wK1U0K0 : sym a b c (fun x y z => tr (y.k * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.k * x.u)))
lemma wK1U0K1 : sym a b c (fun x y z => tr (y.k * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.k * x.u)))
lemma wK1U0K2 : sym a b c (fun x y z => tr (y.k * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.k * x.u)))
lemma wK1U0U0 : sym a b c (fun x y z => tr (y.k * (x.u * x.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.u * x.u)))
lemma wK1U0U1 : sym a b c (fun x y z => tr (y.k * (x.u * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * x.u))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.u * y.u)))
lemma wK1U0U2 : sym a b c (fun x y z => tr (y.k * (x.u * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * z.u))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.u * z.u)))
lemma wK1U0V1 : sym a b c (fun x y z => tr (y.k * (x.u * y.v))) = sym a b c (fun x y z => tr (x.k * (y.u * x.v))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.u * y.v)))
lemma wK1U0V2 : sym a b c (fun x y z => tr (y.k * (x.u * z.v))) = sym a b c (fun x y z => tr (x.k * (y.u * z.v))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.u * z.v)))
lemma wK1V0 : sym a b c (fun x y z => tr (y.k * x.v)) = sym a b c (fun x y z => tr (x.k * y.v)) :=
  permyxz a b c (fun x y z => tr (y.k * x.v))
lemma wK1V0H0 : sym a b c (fun x y z => tr (y.k * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * x.v)))
lemma wK1V0H1 : sym a b c (fun x y z => tr (y.k * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.k * x.v)))
lemma wK1V0H2 : sym a b c (fun x y z => tr (y.k * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.k * x.v)))
lemma wK1V0K0 : sym a b c (fun x y z => tr (y.k * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.k * x.v)))
lemma wK1V0K1 : sym a b c (fun x y z => tr (y.k * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.k * x.v)))
lemma wK1V0K2 : sym a b c (fun x y z => tr (y.k * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.k * x.v)))
lemma wK1V0U0 : sym a b c (fun x y z => tr (y.k * (x.v * x.u))) = sym a b c (fun x y z => tr (x.k * (y.v * y.u))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.v * x.u)))
lemma wK1V0U1 : sym a b c (fun x y z => tr (y.k * (x.v * y.u))) = sym a b c (fun x y z => tr (x.k * (y.v * x.u))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.v * y.u)))
lemma wK1V0U2 : sym a b c (fun x y z => tr (y.k * (x.v * z.u))) = sym a b c (fun x y z => tr (x.k * (y.v * z.u))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.v * z.u)))
lemma wK1V0V0 : sym a b c (fun x y z => tr (y.k * (x.v * x.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.v * x.v)))
lemma wK1V0V1 : sym a b c (fun x y z => tr (y.k * (x.v * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * x.v))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.v * y.v)))
lemma wK1V0V2 : sym a b c (fun x y z => tr (y.k * (x.v * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * z.v))) :=
  permyxz a b c (fun x y z => tr (y.k * (x.v * z.v)))
lemma wK2 : sym a b c (fun x y z => tr z.k) = sym a b c (fun x y z => tr x.k) :=
  permyzx a b c (fun x y z => tr z.k)
lemma wK2H0 : sym a b c (fun x y z => tr (z.k * x.h)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  (sym_cyc a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * z.k))
lemma wK2H0H0 : sym a b c (fun x y z => tr (z.k * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.k)))
lemma wK2H0K1 : sym a b c (fun x y z => tr (z.k * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * z.k)))
lemma wK2H0K2 : sym a b c (fun x y z => tr (z.k * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * z.k)))
lemma wK2H0U0 : sym a b c (fun x y z => tr (z.k * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.u * z.k)))
lemma wK2H0U1 : sym a b c (fun x y z => tr (z.k * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * z.k)))
lemma wK2H0U2 : sym a b c (fun x y z => tr (z.k * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * z.k)))
lemma wK2H0V1 : sym a b c (fun x y z => tr (z.k * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * z.k)))
lemma wK2H0V2 : sym a b c (fun x y z => tr (z.k * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * z.k)))
lemma wK2H1 : sym a b c (fun x y z => tr (z.k * y.h)) = sym a b c (fun x y z => tr (x.h * y.k)) :=
  (sym_cyc a b c (fun _x _y _z => _z.k) (fun _x _y _z => _y.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * z.k))
lemma wK2H2 : sym a b c (fun x y z => tr (z.k * z.h)) = sym a b c (fun x y z => tr (x.h * x.k)) :=
  (sym_cyc a b c (fun _x _y _z => _z.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * z.k))
lemma wK2K0 : sym a b c (fun x y z => tr (z.k * x.k)) = sym a b c (fun x y z => tr (x.k * y.k)) :=
  permyzx a b c (fun x y z => tr (z.k * x.k))
lemma wK2K1 : sym a b c (fun x y z => tr (z.k * y.k)) = sym a b c (fun x y z => tr (x.k * y.k)) :=
  permzyx a b c (fun x y z => tr (z.k * y.k))
lemma wK2K2 : sym a b c (fun x y z => tr (z.k * z.k)) = sym a b c (fun x y z => tr (x.k * x.k)) :=
  permyzx a b c (fun x y z => tr (z.k * z.k))
lemma wK2U0 : sym a b c (fun x y z => tr (z.k * x.u)) = sym a b c (fun x y z => tr (x.k * y.u)) :=
  permyzx a b c (fun x y z => tr (z.k * x.u))
lemma wK2U0H0 : sym a b c (fun x y z => tr (z.k * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * x.u)))
lemma wK2U0H1 : sym a b c (fun x y z => tr (z.k * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.k * x.u)))
lemma wK2U0H2 : sym a b c (fun x y z => tr (z.k * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.k * x.u)))
lemma wK2U0K0 : sym a b c (fun x y z => tr (z.k * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.k * x.u)))
lemma wK2U0K1 : sym a b c (fun x y z => tr (z.k * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.k * x.u)))
lemma wK2U0K2 : sym a b c (fun x y z => tr (z.k * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.k * x.u)))
lemma wK2U0U0 : sym a b c (fun x y z => tr (z.k * (x.u * x.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.u * x.u)))
lemma wK2U0U1 : sym a b c (fun x y z => tr (z.k * (x.u * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * z.u))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.u * y.u)))
lemma wK2U0U2 : sym a b c (fun x y z => tr (z.k * (x.u * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * x.u))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.u * z.u)))
lemma wK2U0V1 : sym a b c (fun x y z => tr (z.k * (x.u * y.v))) = sym a b c (fun x y z => tr (x.k * (y.u * z.v))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.u * y.v)))
lemma wK2U0V2 : sym a b c (fun x y z => tr (z.k * (x.u * z.v))) = sym a b c (fun x y z => tr (x.k * (y.u * x.v))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.u * z.v)))
lemma wK2V0 : sym a b c (fun x y z => tr (z.k * x.v)) = sym a b c (fun x y z => tr (x.k * y.v)) :=
  permyzx a b c (fun x y z => tr (z.k * x.v))
lemma wK2V0H0 : sym a b c (fun x y z => tr (z.k * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * x.v)))
lemma wK2V0H1 : sym a b c (fun x y z => tr (z.k * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.k * x.v)))
lemma wK2V0H2 : sym a b c (fun x y z => tr (z.k * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.k * x.v)))
lemma wK2V0K0 : sym a b c (fun x y z => tr (z.k * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.k * x.v)))
lemma wK2V0K1 : sym a b c (fun x y z => tr (z.k * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.k * x.v)))
lemma wK2V0K2 : sym a b c (fun x y z => tr (z.k * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.k * x.v)))
lemma wK2V0U0 : sym a b c (fun x y z => tr (z.k * (x.v * x.u))) = sym a b c (fun x y z => tr (x.k * (y.v * y.u))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.v * x.u)))
lemma wK2V0U1 : sym a b c (fun x y z => tr (z.k * (x.v * y.u))) = sym a b c (fun x y z => tr (x.k * (y.v * z.u))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.v * y.u)))
lemma wK2V0U2 : sym a b c (fun x y z => tr (z.k * (x.v * z.u))) = sym a b c (fun x y z => tr (x.k * (y.v * x.u))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.v * z.u)))
lemma wK2V0V0 : sym a b c (fun x y z => tr (z.k * (x.v * x.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.v * x.v)))
lemma wK2V0V1 : sym a b c (fun x y z => tr (z.k * (x.v * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * z.v))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.v * y.v)))
lemma wK2V0V2 : sym a b c (fun x y z => tr (z.k * (x.v * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * x.v))) :=
  permyzx a b c (fun x y z => tr (z.k * (x.v * z.v)))
lemma wU0H0 : sym a b c (fun x y z => tr (x.u * x.h)) = sym a b c (fun x y z => tr (x.h * x.u)) :=
  (sym_cyc a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * x.u))
lemma wU0H0H0 : sym a b c (fun x y z => tr (x.u * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * x.u)))
lemma wU0H0H1 : sym a b c (fun x y z => tr (x.u * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * x.u)))
lemma wU0H0H2 : sym a b c (fun x y z => tr (x.u * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * x.u)))
lemma wU0H0K0 : sym a b c (fun x y z => tr (x.u * (x.h * x.k))) = sym a b c (fun x y z => tr (x.h * (x.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.u)))
lemma wU0H0K1 : sym a b c (fun x y z => tr (x.u * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * x.u)))
lemma wU0H0K2 : sym a b c (fun x y z => tr (x.u * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * x.u)))
lemma wU0H0U0 : sym a b c (fun x y z => tr (x.u * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * x.u)))
lemma wU0H0U1 : sym a b c (fun x y z => tr (x.u * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * x.u)))
lemma wU0H0U2 : sym a b c (fun x y z => tr (x.u * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * x.u)))
lemma wU0H0V0 : sym a b c (fun x y z => tr (x.u * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (x.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.v * x.u)))
lemma wU0H0V1 : sym a b c (fun x y z => tr (x.u * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * x.u)))
lemma wU0H0V2 : sym a b c (fun x y z => tr (x.u * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * x.u)))
lemma wU0H1 : sym a b c (fun x y z => tr (x.u * y.h)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * x.u))
lemma wU0H1H0 : sym a b c (fun x y z => tr (x.u * (y.h * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.h * x.u)))
lemma wU0H1H1 : sym a b c (fun x y z => tr (x.u * (y.h * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.u)))
lemma wU0H1H2 : sym a b c (fun x y z => tr (x.u * (y.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _z.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.h * x.u)))
lemma wU0H1K0 : sym a b c (fun x y z => tr (x.u * (y.h * x.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.u)))
lemma wU0H1K1 : sym a b c (fun x y z => tr (x.u * (y.h * y.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.k * x.u)))
lemma wU0H1K2 : sym a b c (fun x y z => tr (x.u * (y.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.k * x.u)))
lemma wU0H1U0 : sym a b c (fun x y z => tr (x.u * (y.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.u)))
lemma wU0H1V0 : sym a b c (fun x y z => tr (x.u * (y.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.u)))
lemma wU0H2 : sym a b c (fun x y z => tr (x.u * z.h)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * x.u))
lemma wU0H2H0 : sym a b c (fun x y z => tr (x.u * (z.h * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.h * x.u)))
lemma wU0H2H1 : sym a b c (fun x y z => tr (x.u * (z.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _y.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.h * x.u)))
lemma wU0H2H2 : sym a b c (fun x y z => tr (x.u * (z.h * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.u)))
lemma wU0H2K0 : sym a b c (fun x y z => tr (x.u * (z.h * x.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.u)))
lemma wU0H2K1 : sym a b c (fun x y z => tr (x.u * (z.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.k * x.u)))
lemma wU0H2K2 : sym a b c (fun x y z => tr (x.u * (z.h * z.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.k * x.u)))
lemma wU0H2U0 : sym a b c (fun x y z => tr (x.u * (z.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.u)))
lemma wU0H2V0 : sym a b c (fun x y z => tr (x.u * (z.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.u)))
lemma wU0K0 : sym a b c (fun x y z => tr (x.u * x.k)) = sym a b c (fun x y z => tr (x.k * x.u)) :=
  (sym_cyc a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * x.u))
lemma wU0K0H0 : sym a b c (fun x y z => tr (x.u * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * x.u)))
lemma wU0K0H1 : sym a b c (fun x y z => tr (x.u * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.k)))
lemma wU0K0H2 : sym a b c (fun x y z => tr (x.u * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.k)))
lemma wU0K0K0 : sym a b c (fun x y z => tr (x.u * (x.k * x.k))) = sym a b c (fun x y z => tr (x.k * (x.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.k * x.u)))
lemma wU0K0K1 : sym a b c (fun x y z => tr (x.u * (x.k * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.k * x.u)))
lemma wU0K0K2 : sym a b c (fun x y z => tr (x.u * (x.k * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.k * x.u)))
lemma wU0K0U0 : sym a b c (fun x y z => tr (x.u * (x.k * x.u))) = sym a b c (fun x y z => tr (x.k * (x.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.u * x.u)))
lemma wU0K0U1 : sym a b c (fun x y z => tr (x.u * (x.k * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * x.u)))
lemma wU0K0U2 : sym a b c (fun x y z => tr (x.u * (x.k * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * x.u)))
lemma wU0K0V0 : sym a b c (fun x y z => tr (x.u * (x.k * x.v))) = sym a b c (fun x y z => tr (x.k * (x.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.v * x.u)))
lemma wU0K0V1 : sym a b c (fun x y z => tr (x.u * (x.k * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * x.u)))
lemma wU0K0V2 : sym a b c (fun x y z => tr (x.u * (x.k * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * x.u)))
lemma wU0K1 : sym a b c (fun x y z => tr (x.u * y.k)) = sym a b c (fun x y z => tr (x.k * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * x.u))
lemma wU0K1H0 : sym a b c (fun x y z => tr (x.u * (y.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * y.k)))
lemma wU0K1H1 : sym a b c (fun x y z => tr (x.u * (y.k * y.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.h * x.u)))
lemma wU0K1H2 : sym a b c (fun x y z => tr (x.u * (y.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.u * y.k)))
lemma wU0K1K0 : sym a b c (fun x y z => tr (x.u * (y.k * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.k * x.u)))
lemma wU0K1K1 : sym a b c (fun x y z => tr (x.u * (y.k * y.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.k * x.u)))
lemma wU0K1K2 : sym a b c (fun x y z => tr (x.u * (y.k * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.k * x.u)))
lemma wU0K1U0 : sym a b c (fun x y z => tr (x.u * (y.k * x.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.u * x.u)))
lemma wU0K1V0 : sym a b c (fun x y z => tr (x.u * (y.k * x.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.v * x.u)))
lemma wU0K2 : sym a b c (fun x y z => tr (x.u * z.k)) = sym a b c (fun x y z => tr (x.k * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * x.u))
lemma wU0K2H0 : sym a b c (fun x y z => tr (x.u * (z.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.u * z.k)))
lemma wU0K2H1 : sym a b c (fun x y z => tr (x.u * (z.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.u * z.k)))
lemma wU0K2H2 : sym a b c (fun x y z => tr (x.u * (z.k * z.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.h * x.u)))
lemma wU0K2K0 : sym a b c (fun x y z => tr (x.u * (z.k * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.k * x.u)))
lemma wU0K2K1 : sym a b c (fun x y z => tr (x.u * (z.k * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.k * x.u)))
lemma wU0K2K2 : sym a b c (fun x y z => tr (x.u * (z.k * z.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.k * x.u)))
lemma wU0K2U0 : sym a b c (fun x y z => tr (x.u * (z.k * x.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.u * x.u)))
lemma wU0K2V0 : sym a b c (fun x y z => tr (x.u * (z.k * x.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.v * x.u)))
lemma wU0U0H0 : sym a b c (fun x y z => tr (x.u * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (x.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * x.u)))
lemma wU0U0H1 : sym a b c (fun x y z => tr (x.u * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.u)))
lemma wU0U0H2 : sym a b c (fun x y z => tr (x.u * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.u)))
lemma wU0U0K0 : sym a b c (fun x y z => tr (x.u * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (x.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.u * x.u)))
lemma wU0U0K1 : sym a b c (fun x y z => tr (x.u * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.u * x.u)))
lemma wU0U0K2 : sym a b c (fun x y z => tr (x.u * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.u * x.u)))
lemma wU0U0U2 : sym a b c (fun x y z => tr (x.u * (x.u * z.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.u))) :=
  permxzy a b c (fun x y z => tr (x.u * (x.u * z.u)))
lemma wU0U0V2 : sym a b c (fun x y z => tr (x.u * (x.u * z.v))) = sym a b c (fun x y z => tr (x.u * (x.u * y.v))) :=
  permxzy a b c (fun x y z => tr (x.u * (x.u * z.v)))
lemma wU0U2 : sym a b c (fun x y z => tr (x.u * z.u)) = sym a b c (fun x y z => tr (x.u * y.u)) :=
  permxzy a b c (fun x y z => tr (x.u * z.u))
lemma wU0V0H0 : sym a b c (fun x y z => tr (x.u * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (x.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * x.v)))
lemma wU0V0H1 : sym a b c (fun x y z => tr (x.u * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.v)))
lemma wU0V0H2 : sym a b c (fun x y z => tr (x.u * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.v)))
lemma wU0V0K0 : sym a b c (fun x y z => tr (x.u * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (x.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.u * x.v)))
lemma wU0V0K1 : sym a b c (fun x y z => tr (x.u * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.u * x.v)))
lemma wU0V0K2 : sym a b c (fun x y z => tr (x.u * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.u * x.v)))
lemma wU0V0U0 : sym a b c (fun x y z => tr (x.u * (x.v * x.u))) = sym a b c (fun x y z => tr (x.u * (x.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (x.u * x.v)))
lemma wU0V0U1 : sym a b c (fun x y z => tr (x.u * (x.v * y.u))) = sym a b c (fun x y z => tr (x.u * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.u) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.u * (x.u * x.v)))
lemma wU0V0U2 : sym a b c (fun x y z => tr (x.u * (x.v * z.u))) = sym a b c (fun x y z => tr (x.u * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.u) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.u * (x.u * x.v)))
lemma wU0V0V2 : sym a b c (fun x y z => tr (x.u * (x.v * z.v))) = sym a b c (fun x y z => tr (x.u * (x.v * y.v))) :=
  permxzy a b c (fun x y z => tr (x.u * (x.v * z.v)))
lemma wU0V2 : sym a b c (fun x y z => tr (x.u * z.v)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  permxzy a b c (fun x y z => tr (x.u * z.v))
lemma wU1H0 : sym a b c (fun x y z => tr (y.u * x.h)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * y.u))
lemma wU1H0H0 : sym a b c (fun x y z => tr (y.u * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * y.u)))
lemma wU1H0H1 : sym a b c (fun x y z => tr (y.u * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * y.u)))
lemma wU1H0H2 : sym a b c (fun x y z => tr (y.u * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * y.u)))
lemma wU1H0K1 : sym a b c (fun x y z => tr (y.u * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * y.u)))
lemma wU1H0K2 : sym a b c (fun x y z => tr (y.u * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * y.u)))
lemma wU1H0U0 : sym a b c (fun x y z => tr (y.u * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * y.u)))
lemma wU1H0U1 : sym a b c (fun x y z => tr (y.u * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * y.u)))
lemma wU1H0U2 : sym a b c (fun x y z => tr (y.u * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * y.u)))
lemma wU1H0V0 : sym a b c (fun x y z => tr (y.u * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.v * y.u)))
lemma wU1H0V1 : sym a b c (fun x y z => tr (y.u * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * y.u)))
lemma wU1H0V2 : sym a b c (fun x y z => tr (y.u * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * y.u)))
lemma wU1H1 : sym a b c (fun x y z => tr (y.u * y.h)) = sym a b c (fun x y z => tr (x.h * x.u)) :=
  (sym_cyc a b c (fun _x _y _z => _y.u) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * y.u))
lemma wU1H2 : sym a b c (fun x y z => tr (y.u * z.h)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _y.u) (fun _x _y _z => _z.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * y.u))
lemma wU1K0H0 : sym a b c (fun x y z => tr (y.u * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * y.u)))
lemma wU1K0H1 : sym a b c (fun x y z => tr (y.u * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.u * x.k)))
lemma wU1K0H2 : sym a b c (fun x y z => tr (y.u * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _y.u)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.u * x.k)))
lemma wU1K0U0 : sym a b c (fun x y z => tr (y.u * (x.k * x.u))) = sym a b c (fun x y z => tr (x.k * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.u * y.u)))
lemma wU1K0U1 : sym a b c (fun x y z => tr (y.u * (x.k * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * y.u)))
lemma wU1K0U2 : sym a b c (fun x y z => tr (y.u * (x.k * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * y.u)))
lemma wU1K0V0 : sym a b c (fun x y z => tr (y.u * (x.k * x.v))) = sym a b c (fun x y z => tr (x.k * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.v * y.u)))
lemma wU1K0V1 : sym a b c (fun x y z => tr (y.u * (x.k * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * y.u)))
lemma wU1K0V2 : sym a b c (fun x y z => tr (y.u * (x.k * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * y.u)))
lemma wU1U0 : sym a b c (fun x y z => tr (y.u * x.u)) = sym a b c (fun x y z => tr (x.u * y.u)) :=
  permyxz a b c (fun x y z => tr (y.u * x.u))
lemma wU1U0H0 : sym a b c (fun x y z => tr (y.u * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * x.u)))
lemma wU1U0H1 : sym a b c (fun x y z => tr (y.u * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.u * x.u)))
lemma wU1U0H2 : sym a b c (fun x y z => tr (y.u * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _y.u)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.u * x.u)))
lemma wU1U0K0 : sym a b c (fun x y z => tr (y.u * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * x.u)))
lemma wU1U0K1 : sym a b c (fun x y z => tr (y.u * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.u * x.u)))
lemma wU1U0K2 : sym a b c (fun x y z => tr (y.u * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _y.u)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.u * x.u)))
lemma wU1U0U0 : sym a b c (fun x y z => tr (y.u * (x.u * x.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (x.u * y.u)))
lemma wU1U0U1 : sym a b c (fun x y z => tr (y.u * (x.u * y.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.u) (fun _x _y _z => _y.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.u) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.u * (y.u * x.u)))
lemma wU1U0U2 : sym a b c (fun x y z => tr (y.u * (x.u * z.u))) = sym a b c (fun x y z => tr (x.u * (y.u * z.u))) :=
  permyxz a b c (fun x y z => tr (y.u * (x.u * z.u)))
lemma wU1U0V0 : sym a b c (fun x y z => tr (y.u * (x.u * x.v))) = sym a b c (fun x y z => tr (x.u * (y.u * y.v))) :=
  permyxz a b c (fun x y z => tr (y.u * (x.u * x.v)))
lemma wU1U0V1 : sym a b c (fun x y z => tr (y.u * (x.u * y.v))) = sym a b c (fun x y z => tr (x.u * (y.u * x.v))) :=
  permyxz a b c (fun x y z => tr (y.u * (x.u * y.v)))
lemma wU1U0V2 : sym a b c (fun x y z => tr (y.u * (x.u * z.v))) = sym a b c (fun x y z => tr (x.u * (y.u * z.v))) :=
  permyxz a b c (fun x y z => tr (y.u * (x.u * z.v)))
lemma wU1U1 : sym a b c (fun x y z => tr (y.u * y.u)) = sym a b c (fun x y z => tr (x.u * x.u)) :=
  permyxz a b c (fun x y z => tr (y.u * y.u))
lemma wU1U2 : sym a b c (fun x y z => tr (y.u * z.u)) = sym a b c (fun x y z => tr (x.u * y.u)) :=
  permzxy a b c (fun x y z => tr (y.u * z.u))
lemma wU1V0 : sym a b c (fun x y z => tr (y.u * x.v)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  permyxz a b c (fun x y z => tr (y.u * x.v))
lemma wU1V0H0 : sym a b c (fun x y z => tr (y.u * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * x.v)))
lemma wU1V0H1 : sym a b c (fun x y z => tr (y.u * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.u * x.v)))
lemma wU1V0H2 : sym a b c (fun x y z => tr (y.u * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _y.u)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.u * x.v)))
lemma wU1V0K0 : sym a b c (fun x y z => tr (y.u * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * x.v)))
lemma wU1V0K1 : sym a b c (fun x y z => tr (y.u * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.u * x.v)))
lemma wU1V0K2 : sym a b c (fun x y z => tr (y.u * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _y.u)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.u * x.v)))
lemma wU1V0U0 : sym a b c (fun x y z => tr (y.u * (x.v * x.u))) = sym a b c (fun x y z => tr (x.u * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.u * x.v)))
lemma wU1V0U1 : sym a b c (fun x y z => tr (y.u * (x.v * y.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.u) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.u * (y.u * x.v)))
lemma wU1V0U2 : sym a b c (fun x y z => tr (y.u * (x.v * z.u))) = sym a b c (fun x y z => tr (x.u * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.u) (fun _x _y _z => _y.u)).trans <|
  permzyx a b c (fun x y z => tr (z.u * (y.u * x.v)))
lemma wU1V0V0 : sym a b c (fun x y z => tr (y.u * (x.v * x.v))) = sym a b c (fun x y z => tr (x.u * (y.v * y.v))) :=
  permyxz a b c (fun x y z => tr (y.u * (x.v * x.v)))
lemma wU1V0V1 : sym a b c (fun x y z => tr (y.u * (x.v * y.v))) = sym a b c (fun x y z => tr (x.u * (y.v * x.v))) :=
  permyxz a b c (fun x y z => tr (y.u * (x.v * y.v)))
lemma wU1V0V2 : sym a b c (fun x y z => tr (y.u * (x.v * z.v))) = sym a b c (fun x y z => tr (x.u * (y.v * z.v))) :=
  permyxz a b c (fun x y z => tr (y.u * (x.v * z.v)))
lemma wU1V1 : sym a b c (fun x y z => tr (y.u * y.v)) = sym a b c (fun x y z => tr (x.u * x.v)) :=
  permyxz a b c (fun x y z => tr (y.u * y.v))
lemma wU1V2 : sym a b c (fun x y z => tr (y.u * z.v)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  permzxy a b c (fun x y z => tr (y.u * z.v))
lemma wU2H0 : sym a b c (fun x y z => tr (z.u * x.h)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * z.u))
lemma wU2H0H0 : sym a b c (fun x y z => tr (z.u * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.u)))
lemma wU2H0H1 : sym a b c (fun x y z => tr (z.u * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * z.u)))
lemma wU2H0H2 : sym a b c (fun x y z => tr (z.u * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * z.u)))
lemma wU2H0K1 : sym a b c (fun x y z => tr (z.u * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * z.u)))
lemma wU2H0K2 : sym a b c (fun x y z => tr (z.u * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * z.u)))
lemma wU2H0U0 : sym a b c (fun x y z => tr (z.u * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.u * z.u)))
lemma wU2H0U1 : sym a b c (fun x y z => tr (z.u * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * z.u)))
lemma wU2H0U2 : sym a b c (fun x y z => tr (z.u * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * z.u)))
lemma wU2H0V0 : sym a b c (fun x y z => tr (z.u * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.v * z.u)))
lemma wU2H0V1 : sym a b c (fun x y z => tr (z.u * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * z.u)))
lemma wU2H0V2 : sym a b c (fun x y z => tr (z.u * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * z.u)))
lemma wU2H1 : sym a b c (fun x y z => tr (z.u * y.h)) = sym a b c (fun x y z => tr (x.h * y.u)) :=
  (sym_cyc a b c (fun _x _y _z => _z.u) (fun _x _y _z => _y.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * z.u))
lemma wU2H2 : sym a b c (fun x y z => tr (z.u * z.h)) = sym a b c (fun x y z => tr (x.h * x.u)) :=
  (sym_cyc a b c (fun _x _y _z => _z.u) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * z.u))
lemma wU2K0H0 : sym a b c (fun x y z => tr (z.u * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.h * z.u)))
lemma wU2K0H1 : sym a b c (fun x y z => tr (z.u * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _z.u)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.u * x.k)))
lemma wU2K0H2 : sym a b c (fun x y z => tr (z.u * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.u * x.k)))
lemma wU2K0U0 : sym a b c (fun x y z => tr (z.u * (x.k * x.u))) = sym a b c (fun x y z => tr (x.k * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.u * z.u)))
lemma wU2K0U1 : sym a b c (fun x y z => tr (z.u * (x.k * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * z.u)))
lemma wU2K0U2 : sym a b c (fun x y z => tr (z.u * (x.k * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * z.u)))
lemma wU2K0V0 : sym a b c (fun x y z => tr (z.u * (x.k * x.v))) = sym a b c (fun x y z => tr (x.k * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _x.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.v * z.u)))
lemma wU2K0V1 : sym a b c (fun x y z => tr (z.u * (x.k * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * z.u)))
lemma wU2K0V2 : sym a b c (fun x y z => tr (z.u * (x.k * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * z.u)))
lemma wU2U0 : sym a b c (fun x y z => tr (z.u * x.u)) = sym a b c (fun x y z => tr (x.u * y.u)) :=
  permyzx a b c (fun x y z => tr (z.u * x.u))
lemma wU2U0H0 : sym a b c (fun x y z => tr (z.u * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * x.u)))
lemma wU2U0H1 : sym a b c (fun x y z => tr (z.u * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _z.u)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.u * x.u)))
lemma wU2U0H2 : sym a b c (fun x y z => tr (z.u * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.u * x.u)))
lemma wU2U0K0 : sym a b c (fun x y z => tr (z.u * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (y.u * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * x.u)))
lemma wU2U0K1 : sym a b c (fun x y z => tr (z.u * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (y.u * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _z.u)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.u * x.u)))
lemma wU2U0K2 : sym a b c (fun x y z => tr (z.u * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.u * x.u)))
lemma wU2U0U0 : sym a b c (fun x y z => tr (z.u * (x.u * x.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (x.u * z.u)))
lemma wU2U0U1 : sym a b c (fun x y z => tr (z.u * (x.u * y.u))) = sym a b c (fun x y z => tr (x.u * (y.u * z.u))) :=
  permyzx a b c (fun x y z => tr (z.u * (x.u * y.u)))
lemma wU2U0U2 : sym a b c (fun x y z => tr (z.u * (x.u * z.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.u) (fun _x _y _z => _z.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.u) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.u * (z.u * x.u)))
lemma wU2U0V0 : sym a b c (fun x y z => tr (z.u * (x.u * x.v))) = sym a b c (fun x y z => tr (x.u * (y.u * y.v))) :=
  permyzx a b c (fun x y z => tr (z.u * (x.u * x.v)))
lemma wU2U0V1 : sym a b c (fun x y z => tr (z.u * (x.u * y.v))) = sym a b c (fun x y z => tr (x.u * (y.u * z.v))) :=
  permyzx a b c (fun x y z => tr (z.u * (x.u * y.v)))
lemma wU2U0V2 : sym a b c (fun x y z => tr (z.u * (x.u * z.v))) = sym a b c (fun x y z => tr (x.u * (y.u * x.v))) :=
  permyzx a b c (fun x y z => tr (z.u * (x.u * z.v)))
lemma wU2U1 : sym a b c (fun x y z => tr (z.u * y.u)) = sym a b c (fun x y z => tr (x.u * y.u)) :=
  permzyx a b c (fun x y z => tr (z.u * y.u))
lemma wU2U2 : sym a b c (fun x y z => tr (z.u * z.u)) = sym a b c (fun x y z => tr (x.u * x.u)) :=
  permyzx a b c (fun x y z => tr (z.u * z.u))
lemma wU2V0 : sym a b c (fun x y z => tr (z.u * x.v)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  permyzx a b c (fun x y z => tr (z.u * x.v))
lemma wU2V0H0 : sym a b c (fun x y z => tr (z.u * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * x.v)))
lemma wU2V0H1 : sym a b c (fun x y z => tr (z.u * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _z.u)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.u * x.v)))
lemma wU2V0H2 : sym a b c (fun x y z => tr (z.u * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.u * x.v)))
lemma wU2V0K0 : sym a b c (fun x y z => tr (z.u * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * x.v)))
lemma wU2V0K1 : sym a b c (fun x y z => tr (z.u * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _z.u)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.u * x.v)))
lemma wU2V0K2 : sym a b c (fun x y z => tr (z.u * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.u * x.v)))
lemma wU2V0U0 : sym a b c (fun x y z => tr (z.u * (x.v * x.u))) = sym a b c (fun x y z => tr (x.u * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _x.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.u * x.v)))
lemma wU2V0U1 : sym a b c (fun x y z => tr (z.u * (x.v * y.u))) = sym a b c (fun x y z => tr (x.u * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _y.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.u) (fun _x _y _z => _z.u)).trans <|
  permzxy a b c (fun x y z => tr (y.u * (z.u * x.v)))
lemma wU2V0U2 : sym a b c (fun x y z => tr (z.u * (x.v * z.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.u) (fun _x _y _z => _x.v) (fun _x _y _z => _z.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.u) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.u * (z.u * x.v)))
lemma wU2V0V0 : sym a b c (fun x y z => tr (z.u * (x.v * x.v))) = sym a b c (fun x y z => tr (x.u * (y.v * y.v))) :=
  permyzx a b c (fun x y z => tr (z.u * (x.v * x.v)))
lemma wU2V0V1 : sym a b c (fun x y z => tr (z.u * (x.v * y.v))) = sym a b c (fun x y z => tr (x.u * (y.v * z.v))) :=
  permyzx a b c (fun x y z => tr (z.u * (x.v * y.v)))
lemma wU2V0V2 : sym a b c (fun x y z => tr (z.u * (x.v * z.v))) = sym a b c (fun x y z => tr (x.u * (y.v * x.v))) :=
  permyzx a b c (fun x y z => tr (z.u * (x.v * z.v)))
lemma wU2V1 : sym a b c (fun x y z => tr (z.u * y.v)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  permzyx a b c (fun x y z => tr (z.u * y.v))
lemma wU2V2 : sym a b c (fun x y z => tr (z.u * z.v)) = sym a b c (fun x y z => tr (x.u * x.v)) :=
  permyzx a b c (fun x y z => tr (z.u * z.v))
lemma wV0H0 : sym a b c (fun x y z => tr (x.v * x.h)) = sym a b c (fun x y z => tr (x.h * x.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * x.v))
lemma wV0H0H0 : sym a b c (fun x y z => tr (x.v * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * x.v)))
lemma wV0H0H1 : sym a b c (fun x y z => tr (x.v * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * x.v)))
lemma wV0H0H2 : sym a b c (fun x y z => tr (x.v * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * x.v)))
lemma wV0H0K0 : sym a b c (fun x y z => tr (x.v * (x.h * x.k))) = sym a b c (fun x y z => tr (x.h * (x.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.k * x.v)))
lemma wV0H0K1 : sym a b c (fun x y z => tr (x.v * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * x.v)))
lemma wV0H0K2 : sym a b c (fun x y z => tr (x.v * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * x.v)))
lemma wV0H0U0 : sym a b c (fun x y z => tr (x.v * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * x.v)))
lemma wV0H0U1 : sym a b c (fun x y z => tr (x.v * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * x.v)))
lemma wV0H0U2 : sym a b c (fun x y z => tr (x.v * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * x.v)))
lemma wV0H0V0 : sym a b c (fun x y z => tr (x.v * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (x.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.v * x.v)))
lemma wV0H0V1 : sym a b c (fun x y z => tr (x.v * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * x.v)))
lemma wV0H0V2 : sym a b c (fun x y z => tr (x.v * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * x.v)))
lemma wV0H1 : sym a b c (fun x y z => tr (x.v * y.h)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * x.v))
lemma wV0H1H0 : sym a b c (fun x y z => tr (x.v * (y.h * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.h * x.v)))
lemma wV0H1H1 : sym a b c (fun x y z => tr (x.v * (y.h * y.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.h * x.v)))
lemma wV0H1H2 : sym a b c (fun x y z => tr (x.v * (y.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _z.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.h * x.v)))
lemma wV0H1K0 : sym a b c (fun x y z => tr (x.v * (y.h * x.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.k * x.v)))
lemma wV0H1K1 : sym a b c (fun x y z => tr (x.v * (y.h * y.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.k * x.v)))
lemma wV0H1K2 : sym a b c (fun x y z => tr (x.v * (y.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.k * x.v)))
lemma wV0H1U0 : sym a b c (fun x y z => tr (x.v * (y.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.u * x.v)))
lemma wV0H1V0 : sym a b c (fun x y z => tr (x.v * (y.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.v)))
lemma wV0H2 : sym a b c (fun x y z => tr (x.v * z.h)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * x.v))
lemma wV0H2H0 : sym a b c (fun x y z => tr (x.v * (z.h * x.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.h * x.v)))
lemma wV0H2H1 : sym a b c (fun x y z => tr (x.v * (z.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _y.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.h * x.v)))
lemma wV0H2H2 : sym a b c (fun x y z => tr (x.v * (z.h * z.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.h * x.v)))
lemma wV0H2K0 : sym a b c (fun x y z => tr (x.v * (z.h * x.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.k * x.v)))
lemma wV0H2K1 : sym a b c (fun x y z => tr (x.v * (z.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.k * x.v)))
lemma wV0H2K2 : sym a b c (fun x y z => tr (x.v * (z.h * z.k))) = sym a b c (fun x y z => tr (x.h * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.k * x.v)))
lemma wV0H2U0 : sym a b c (fun x y z => tr (x.v * (z.h * x.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.u * x.v)))
lemma wV0H2V0 : sym a b c (fun x y z => tr (x.v * (z.h * x.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.v)))
lemma wV0K0 : sym a b c (fun x y z => tr (x.v * x.k)) = sym a b c (fun x y z => tr (x.k * x.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * x.v))
lemma wV0K0H0 : sym a b c (fun x y z => tr (x.v * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * x.v)))
lemma wV0K0H1 : sym a b c (fun x y z => tr (x.v * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.k)))
lemma wV0K0H2 : sym a b c (fun x y z => tr (x.v * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.k)))
lemma wV0K0K0 : sym a b c (fun x y z => tr (x.v * (x.k * x.k))) = sym a b c (fun x y z => tr (x.k * (x.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.k * x.v)))
lemma wV0K0K1 : sym a b c (fun x y z => tr (x.v * (x.k * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.k * x.v)))
lemma wV0K0K2 : sym a b c (fun x y z => tr (x.v * (x.k * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.k * x.v)))
lemma wV0K0U0 : sym a b c (fun x y z => tr (x.v * (x.k * x.u))) = sym a b c (fun x y z => tr (x.k * (x.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.u * x.v)))
lemma wV0K0U1 : sym a b c (fun x y z => tr (x.v * (x.k * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * x.v)))
lemma wV0K0U2 : sym a b c (fun x y z => tr (x.v * (x.k * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * x.v)))
lemma wV0K0V0 : sym a b c (fun x y z => tr (x.v * (x.k * x.v))) = sym a b c (fun x y z => tr (x.k * (x.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.v * x.v)))
lemma wV0K0V1 : sym a b c (fun x y z => tr (x.v * (x.k * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * x.v)))
lemma wV0K0V2 : sym a b c (fun x y z => tr (x.v * (x.k * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * x.v)))
lemma wV0K1 : sym a b c (fun x y z => tr (x.v * y.k)) = sym a b c (fun x y z => tr (x.k * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * x.v))
lemma wV0K1H0 : sym a b c (fun x y z => tr (x.v * (y.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.v * y.k)))
lemma wV0K1H1 : sym a b c (fun x y z => tr (x.v * (y.k * y.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.h * x.v)))
lemma wV0K1H2 : sym a b c (fun x y z => tr (x.v * (y.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _y.k) (fun _x _y _z => _z.h) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.v * y.k)))
lemma wV0K1K0 : sym a b c (fun x y z => tr (x.v * (y.k * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _x.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.k * x.v)))
lemma wV0K1K1 : sym a b c (fun x y z => tr (x.v * (y.k * y.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _y.k)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.k * x.v)))
lemma wV0K1K2 : sym a b c (fun x y z => tr (x.v * (y.k * z.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _z.k)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.k * x.v)))
lemma wV0K1U0 : sym a b c (fun x y z => tr (x.v * (y.k * x.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _x.u)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.u * x.v)))
lemma wV0K1V0 : sym a b c (fun x y z => tr (x.v * (y.k * x.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.v * x.v)))
lemma wV0K2 : sym a b c (fun x y z => tr (x.v * z.k)) = sym a b c (fun x y z => tr (x.k * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * x.v))
lemma wV0K2H0 : sym a b c (fun x y z => tr (x.v * (z.k * x.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.v * z.k)))
lemma wV0K2H1 : sym a b c (fun x y z => tr (x.v * (z.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _z.k) (fun _x _y _z => _y.h) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.v * z.k)))
lemma wV0K2H2 : sym a b c (fun x y z => tr (x.v * (z.k * z.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.h * x.v)))
lemma wV0K2K0 : sym a b c (fun x y z => tr (x.v * (z.k * x.k))) = sym a b c (fun x y z => tr (x.k * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _x.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.k * x.v)))
lemma wV0K2K1 : sym a b c (fun x y z => tr (x.v * (z.k * y.k))) = sym a b c (fun x y z => tr (x.k * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _y.k)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.k * x.v)))
lemma wV0K2K2 : sym a b c (fun x y z => tr (x.v * (z.k * z.k))) = sym a b c (fun x y z => tr (x.k * (x.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _z.k)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.k * x.v)))
lemma wV0K2U0 : sym a b c (fun x y z => tr (x.v * (z.k * x.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _x.u)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.u * x.v)))
lemma wV0K2V0 : sym a b c (fun x y z => tr (x.v * (z.k * x.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.v * x.v)))
lemma wV0U0 : sym a b c (fun x y z => tr (x.v * x.u)) = sym a b c (fun x y z => tr (x.u * x.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * x.v))
lemma wV0U0H0 : sym a b c (fun x y z => tr (x.v * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (x.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.v * x.u)))
lemma wV0U0H1 : sym a b c (fun x y z => tr (x.v * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.u)))
lemma wV0U0H2 : sym a b c (fun x y z => tr (x.v * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.u)))
lemma wV0U0U0 : sym a b c (fun x y z => tr (x.v * (x.u * x.u))) = sym a b c (fun x y z => tr (x.u * (x.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (x.u * x.v)))
lemma wV0U0U1 : sym a b c (fun x y z => tr (x.v * (x.u * y.u))) = sym a b c (fun x y z => tr (x.u * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.u * x.v)))
lemma wV0U0U2 : sym a b c (fun x y z => tr (x.v * (x.u * z.u))) = sym a b c (fun x y z => tr (x.u * (y.u * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.u * x.v)))
lemma wV0U0V0 : sym a b c (fun x y z => tr (x.v * (x.u * x.v))) = sym a b c (fun x y z => tr (x.u * (x.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (x.v * x.v)))
lemma wV0U0V1 : sym a b c (fun x y z => tr (x.v * (x.u * y.v))) = sym a b c (fun x y z => tr (x.u * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.v * x.v)))
lemma wV0U0V2 : sym a b c (fun x y z => tr (x.v * (x.u * z.v))) = sym a b c (fun x y z => tr (x.u * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.v * x.v)))
lemma wV0U1 : sym a b c (fun x y z => tr (x.v * y.u)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.u * x.v))
lemma wV0U2 : sym a b c (fun x y z => tr (x.v * z.u)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.u * x.v))
lemma wV0V0H0 : sym a b c (fun x y z => tr (x.v * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (x.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.v * x.v)))
lemma wV0V0H1 : sym a b c (fun x y z => tr (x.v * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (x.v * x.v)))
lemma wV0V0H2 : sym a b c (fun x y z => tr (x.v * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (x.v * x.v)))
lemma wV0V0K0 : sym a b c (fun x y z => tr (x.v * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (x.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.v * x.v)))
lemma wV0V0K1 : sym a b c (fun x y z => tr (x.v * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (x.v * x.v)))
lemma wV0V0K2 : sym a b c (fun x y z => tr (x.v * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (x.v * x.v)))
lemma wV0V0U0 : sym a b c (fun x y z => tr (x.v * (x.v * x.u))) = sym a b c (fun x y z => tr (x.u * (x.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (x.v * x.v)))
lemma wV0V0U1 : sym a b c (fun x y z => tr (x.v * (x.v * y.u))) = sym a b c (fun x y z => tr (x.u * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.u) (fun _x _y _z => _x.v)).trans <|
  permyxz a b c (fun x y z => tr (y.u * (x.v * x.v)))
lemma wV0V0U2 : sym a b c (fun x y z => tr (x.v * (x.v * z.u))) = sym a b c (fun x y z => tr (x.u * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.u) (fun _x _y _z => _x.v)).trans <|
  permyzx a b c (fun x y z => tr (z.u * (x.v * x.v)))
lemma wV0V0V2 : sym a b c (fun x y z => tr (x.v * (x.v * z.v))) = sym a b c (fun x y z => tr (x.v * (x.v * y.v))) :=
  permxzy a b c (fun x y z => tr (x.v * (x.v * z.v)))
lemma wV0V2 : sym a b c (fun x y z => tr (x.v * z.v)) = sym a b c (fun x y z => tr (x.v * y.v)) :=
  permxzy a b c (fun x y z => tr (x.v * z.v))
lemma wV1H0 : sym a b c (fun x y z => tr (y.v * x.h)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * y.v))
lemma wV1H0H0 : sym a b c (fun x y z => tr (y.v * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.h * y.v)))
lemma wV1H0H1 : sym a b c (fun x y z => tr (y.v * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * y.v)))
lemma wV1H0H2 : sym a b c (fun x y z => tr (y.v * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * y.v)))
lemma wV1H0K1 : sym a b c (fun x y z => tr (y.v * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * y.v)))
lemma wV1H0K2 : sym a b c (fun x y z => tr (y.v * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * y.v)))
lemma wV1H0U0 : sym a b c (fun x y z => tr (y.v * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.u * y.v)))
lemma wV1H0U1 : sym a b c (fun x y z => tr (y.v * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * y.v)))
lemma wV1H0U2 : sym a b c (fun x y z => tr (y.v * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * y.v)))
lemma wV1H0V0 : sym a b c (fun x y z => tr (y.v * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (x.v * y.v)))
lemma wV1H0V1 : sym a b c (fun x y z => tr (y.v * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * y.v)))
lemma wV1H0V2 : sym a b c (fun x y z => tr (y.v * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * y.v)))
lemma wV1H1 : sym a b c (fun x y z => tr (y.v * y.h)) = sym a b c (fun x y z => tr (x.h * x.v)) :=
  (sym_cyc a b c (fun _x _y _z => _y.v) (fun _x _y _z => _y.h)).trans <|
  permyxz a b c (fun x y z => tr (y.h * y.v))
lemma wV1H2 : sym a b c (fun x y z => tr (y.v * z.h)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _y.v) (fun _x _y _z => _z.h)).trans <|
  permzyx a b c (fun x y z => tr (z.h * y.v))
lemma wV1K0H0 : sym a b c (fun x y z => tr (y.v * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.h * y.v)))
lemma wV1K0H1 : sym a b c (fun x y z => tr (y.v * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _y.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.v * x.k)))
lemma wV1K0H2 : sym a b c (fun x y z => tr (y.v * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _y.v)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.v * x.k)))
lemma wV1K0U0 : sym a b c (fun x y z => tr (y.v * (x.k * x.u))) = sym a b c (fun x y z => tr (x.k * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.u * y.v)))
lemma wV1K0U1 : sym a b c (fun x y z => tr (y.v * (x.k * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * y.v)))
lemma wV1K0U2 : sym a b c (fun x y z => tr (y.v * (x.k * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * y.v)))
lemma wV1K0V0 : sym a b c (fun x y z => tr (y.v * (x.k * x.v))) = sym a b c (fun x y z => tr (x.k * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (x.v * y.v)))
lemma wV1K0V1 : sym a b c (fun x y z => tr (y.v * (x.k * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * y.v)))
lemma wV1K0V2 : sym a b c (fun x y z => tr (y.v * (x.k * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * y.v)))
lemma wV1U0 : sym a b c (fun x y z => tr (y.v * x.u)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * y.v))
lemma wV1U0H0 : sym a b c (fun x y z => tr (y.v * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * x.u)))
lemma wV1U0H1 : sym a b c (fun x y z => tr (y.v * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _y.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.v * x.u)))
lemma wV1U0H2 : sym a b c (fun x y z => tr (y.v * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _y.v)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.v * x.u)))
lemma wV1U0K0 : sym a b c (fun x y z => tr (y.v * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * x.u)))
lemma wV1U0K1 : sym a b c (fun x y z => tr (y.v * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _y.v)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.v * x.u)))
lemma wV1U0K2 : sym a b c (fun x y z => tr (y.v * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _y.v)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.v * x.u)))
lemma wV1U0U0 : sym a b c (fun x y z => tr (y.v * (x.u * x.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (x.u * y.v)))
lemma wV1U0U1 : sym a b c (fun x y z => tr (y.v * (x.u * y.u))) = sym a b c (fun x y z => tr (x.u * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.u * y.v)))
lemma wV1U0U2 : sym a b c (fun x y z => tr (y.v * (x.u * z.u))) = sym a b c (fun x y z => tr (x.u * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.u * y.v)))
lemma wV1U0V0 : sym a b c (fun x y z => tr (y.v * (x.u * x.v))) = sym a b c (fun x y z => tr (x.u * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (x.v * y.v)))
lemma wV1U0V1 : sym a b c (fun x y z => tr (y.v * (x.u * y.v))) = sym a b c (fun x y z => tr (x.u * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.v * y.v)))
lemma wV1U0V2 : sym a b c (fun x y z => tr (y.v * (x.u * z.v))) = sym a b c (fun x y z => tr (x.u * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.v * y.v)))
lemma wV1U1 : sym a b c (fun x y z => tr (y.v * y.u)) = sym a b c (fun x y z => tr (x.u * x.v)) :=
  (sym_cyc a b c (fun _x _y _z => _y.v) (fun _x _y _z => _y.u)).trans <|
  permyxz a b c (fun x y z => tr (y.u * y.v))
lemma wV1U2 : sym a b c (fun x y z => tr (y.v * z.u)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _y.v) (fun _x _y _z => _z.u)).trans <|
  permzyx a b c (fun x y z => tr (z.u * y.v))
lemma wV1V0 : sym a b c (fun x y z => tr (y.v * x.v)) = sym a b c (fun x y z => tr (x.v * y.v)) :=
  permyxz a b c (fun x y z => tr (y.v * x.v))
lemma wV1V0H0 : sym a b c (fun x y z => tr (y.v * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * x.v)))
lemma wV1V0H1 : sym a b c (fun x y z => tr (y.v * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _y.v)).trans <|
  permyxz a b c (fun x y z => tr (y.h * (y.v * x.v)))
lemma wV1V0H2 : sym a b c (fun x y z => tr (y.v * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _y.v)).trans <|
  permzyx a b c (fun x y z => tr (z.h * (y.v * x.v)))
lemma wV1V0K0 : sym a b c (fun x y z => tr (y.v * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * x.v)))
lemma wV1V0K1 : sym a b c (fun x y z => tr (y.v * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _y.v)).trans <|
  permyxz a b c (fun x y z => tr (y.k * (y.v * x.v)))
lemma wV1V0K2 : sym a b c (fun x y z => tr (y.v * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _y.v)).trans <|
  permzyx a b c (fun x y z => tr (z.k * (y.v * x.v)))
lemma wV1V0U0 : sym a b c (fun x y z => tr (y.v * (x.v * x.u))) = sym a b c (fun x y z => tr (x.u * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.v * x.v)))
lemma wV1V0U1 : sym a b c (fun x y z => tr (y.v * (x.v * y.u))) = sym a b c (fun x y z => tr (x.u * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.u) (fun _x _y _z => _y.v)).trans <|
  permyxz a b c (fun x y z => tr (y.u * (y.v * x.v)))
lemma wV1V0U2 : sym a b c (fun x y z => tr (y.v * (x.v * z.u))) = sym a b c (fun x y z => tr (x.u * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.u) (fun _x _y _z => _y.v)).trans <|
  permzyx a b c (fun x y z => tr (z.u * (y.v * x.v)))
lemma wV1V0V0 : sym a b c (fun x y z => tr (y.v * (x.v * x.v))) = sym a b c (fun x y z => tr (x.v * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.v)).trans <|
  permxyz a b c (fun x y z => tr (x.v * (x.v * y.v)))
lemma wV1V0V1 : sym a b c (fun x y z => tr (y.v * (x.v * y.v))) = sym a b c (fun x y z => tr (x.v * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _y.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.v)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.v) (fun _x _y _z => _y.v)).trans <|
  permyxz a b c (fun x y z => tr (y.v * (y.v * x.v)))
lemma wV1V0V2 : sym a b c (fun x y z => tr (y.v * (x.v * z.v))) = sym a b c (fun x y z => tr (x.v * (y.v * z.v))) :=
  permyxz a b c (fun x y z => tr (y.v * (x.v * z.v)))
lemma wV1V1 : sym a b c (fun x y z => tr (y.v * y.v)) = sym a b c (fun x y z => tr (x.v * x.v)) :=
  permyxz a b c (fun x y z => tr (y.v * y.v))
lemma wV1V2 : sym a b c (fun x y z => tr (y.v * z.v)) = sym a b c (fun x y z => tr (x.v * y.v)) :=
  permzxy a b c (fun x y z => tr (y.v * z.v))
lemma wV2H0 : sym a b c (fun x y z => tr (z.v * x.h)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * z.v))
lemma wV2H0H0 : sym a b c (fun x y z => tr (z.v * (x.h * x.h))) = sym a b c (fun x y z => tr (x.h * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.h * z.v)))
lemma wV2H0H1 : sym a b c (fun x y z => tr (z.v * (x.h * y.h))) = sym a b c (fun x y z => tr (x.h * (y.h * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.h)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.h * z.v)))
lemma wV2H0H2 : sym a b c (fun x y z => tr (z.v * (x.h * z.h))) = sym a b c (fun x y z => tr (x.h * (y.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.h)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.h * z.v)))
lemma wV2H0K1 : sym a b c (fun x y z => tr (z.v * (x.h * y.k))) = sym a b c (fun x y z => tr (x.h * (y.k * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.k)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.k * z.v)))
lemma wV2H0K2 : sym a b c (fun x y z => tr (z.v * (x.h * z.k))) = sym a b c (fun x y z => tr (x.h * (y.k * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.k)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.k * z.v)))
lemma wV2H0U0 : sym a b c (fun x y z => tr (z.v * (x.h * x.u))) = sym a b c (fun x y z => tr (x.h * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.u * z.v)))
lemma wV2H0U1 : sym a b c (fun x y z => tr (z.v * (x.h * y.u))) = sym a b c (fun x y z => tr (x.h * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.u * z.v)))
lemma wV2H0U2 : sym a b c (fun x y z => tr (z.v * (x.h * z.u))) = sym a b c (fun x y z => tr (x.h * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.u * z.v)))
lemma wV2H0V0 : sym a b c (fun x y z => tr (z.v * (x.h * x.v))) = sym a b c (fun x y z => tr (x.h * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _x.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (x.v * z.v)))
lemma wV2H0V1 : sym a b c (fun x y z => tr (z.v * (x.h * y.v))) = sym a b c (fun x y z => tr (x.h * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.h * (y.v * z.v)))
lemma wV2H0V2 : sym a b c (fun x y z => tr (z.v * (x.h * z.v))) = sym a b c (fun x y z => tr (x.h * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * z.v)))
lemma wV2H1 : sym a b c (fun x y z => tr (z.v * y.h)) = sym a b c (fun x y z => tr (x.h * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _z.v) (fun _x _y _z => _y.h)).trans <|
  permzxy a b c (fun x y z => tr (y.h * z.v))
lemma wV2H2 : sym a b c (fun x y z => tr (z.v * z.h)) = sym a b c (fun x y z => tr (x.h * x.v)) :=
  (sym_cyc a b c (fun _x _y _z => _z.v) (fun _x _y _z => _z.h)).trans <|
  permyzx a b c (fun x y z => tr (z.h * z.v))
lemma wV2K0H0 : sym a b c (fun x y z => tr (z.v * (x.k * x.h))) = sym a b c (fun x y z => tr (x.k * (x.h * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.h)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.h * z.v)))
lemma wV2K0H1 : sym a b c (fun x y z => tr (z.v * (x.k * y.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _y.h) (fun _x _y _z => _z.v)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.v * x.k)))
lemma wV2K0H2 : sym a b c (fun x y z => tr (z.v * (x.k * z.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.k))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.k) (fun _x _y _z => _z.h) (fun _x _y _z => _z.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.v * x.k)))
lemma wV2K0U0 : sym a b c (fun x y z => tr (z.v * (x.k * x.u))) = sym a b c (fun x y z => tr (x.k * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.u * z.v)))
lemma wV2K0U1 : sym a b c (fun x y z => tr (z.v * (x.k * y.u))) = sym a b c (fun x y z => tr (x.k * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.u * z.v)))
lemma wV2K0U2 : sym a b c (fun x y z => tr (z.v * (x.k * z.u))) = sym a b c (fun x y z => tr (x.k * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.u * z.v)))
lemma wV2K0V0 : sym a b c (fun x y z => tr (z.v * (x.k * x.v))) = sym a b c (fun x y z => tr (x.k * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _x.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (x.v * z.v)))
lemma wV2K0V1 : sym a b c (fun x y z => tr (z.v * (x.k * y.v))) = sym a b c (fun x y z => tr (x.k * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.k * (y.v * z.v)))
lemma wV2K0V2 : sym a b c (fun x y z => tr (z.v * (x.k * z.v))) = sym a b c (fun x y z => tr (x.k * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * z.v)))
lemma wV2U0 : sym a b c (fun x y z => tr (z.v * x.u)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.u * z.v))
lemma wV2U0H0 : sym a b c (fun x y z => tr (z.v * (x.u * x.h))) = sym a b c (fun x y z => tr (x.h * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * x.u)))
lemma wV2U0H1 : sym a b c (fun x y z => tr (z.v * (x.u * y.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.h) (fun _x _y _z => _z.v)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.v * x.u)))
lemma wV2U0H2 : sym a b c (fun x y z => tr (z.v * (x.u * z.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.h) (fun _x _y _z => _z.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.v * x.u)))
lemma wV2U0K0 : sym a b c (fun x y z => tr (z.v * (x.u * x.k))) = sym a b c (fun x y z => tr (x.k * (y.v * x.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * x.u)))
lemma wV2U0K1 : sym a b c (fun x y z => tr (z.v * (x.u * y.k))) = sym a b c (fun x y z => tr (x.k * (y.v * z.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _y.k) (fun _x _y _z => _z.v)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.v * x.u)))
lemma wV2U0K2 : sym a b c (fun x y z => tr (z.v * (x.u * z.k))) = sym a b c (fun x y z => tr (x.k * (x.v * y.u))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.u) (fun _x _y _z => _z.k) (fun _x _y _z => _z.v)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.v * x.u)))
lemma wV2U0U0 : sym a b c (fun x y z => tr (z.v * (x.u * x.u))) = sym a b c (fun x y z => tr (x.u * (x.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.u)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (x.u * z.v)))
lemma wV2U0U1 : sym a b c (fun x y z => tr (z.v * (x.u * y.u))) = sym a b c (fun x y z => tr (x.u * (y.u * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.u)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.u * z.v)))
lemma wV2U0U2 : sym a b c (fun x y z => tr (z.v * (x.u * z.u))) = sym a b c (fun x y z => tr (x.u * (y.u * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.u)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.u * z.v)))
lemma wV2U0V0 : sym a b c (fun x y z => tr (z.v * (x.u * x.v))) = sym a b c (fun x y z => tr (x.u * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _x.v)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (x.v * z.v)))
lemma wV2U0V1 : sym a b c (fun x y z => tr (z.v * (x.u * y.v))) = sym a b c (fun x y z => tr (x.u * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _y.v)).trans <|
  permxyz a b c (fun x y z => tr (x.u * (y.v * z.v)))
lemma wV2U0V2 : sym a b c (fun x y z => tr (z.v * (x.u * z.v))) = sym a b c (fun x y z => tr (x.u * (y.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.v * z.v)))
lemma wV2U1 : sym a b c (fun x y z => tr (z.v * y.u)) = sym a b c (fun x y z => tr (x.u * y.v)) :=
  (sym_cyc a b c (fun _x _y _z => _z.v) (fun _x _y _z => _y.u)).trans <|
  permzxy a b c (fun x y z => tr (y.u * z.v))
lemma wV2U2 : sym a b c (fun x y z => tr (z.v * z.u)) = sym a b c (fun x y z => tr (x.u * x.v)) :=
  (sym_cyc a b c (fun _x _y _z => _z.v) (fun _x _y _z => _z.u)).trans <|
  permyzx a b c (fun x y z => tr (z.u * z.v))
lemma wV2V0 : sym a b c (fun x y z => tr (z.v * x.v)) = sym a b c (fun x y z => tr (x.v * y.v)) :=
  permyzx a b c (fun x y z => tr (z.v * x.v))
lemma wV2V0H0 : sym a b c (fun x y z => tr (z.v * (x.v * x.h))) = sym a b c (fun x y z => tr (x.h * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.h) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.h * (z.v * x.v)))
lemma wV2V0H1 : sym a b c (fun x y z => tr (z.v * (x.v * y.h))) = sym a b c (fun x y z => tr (x.h * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.h) (fun _x _y _z => _z.v)).trans <|
  permzxy a b c (fun x y z => tr (y.h * (z.v * x.v)))
lemma wV2V0H2 : sym a b c (fun x y z => tr (z.v * (x.v * z.h))) = sym a b c (fun x y z => tr (x.h * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.h)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.h) (fun _x _y _z => _z.v)).trans <|
  permyzx a b c (fun x y z => tr (z.h * (z.v * x.v)))
lemma wV2V0K0 : sym a b c (fun x y z => tr (z.v * (x.v * x.k))) = sym a b c (fun x y z => tr (x.k * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.k) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.k * (z.v * x.v)))
lemma wV2V0K1 : sym a b c (fun x y z => tr (z.v * (x.v * y.k))) = sym a b c (fun x y z => tr (x.k * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.k) (fun _x _y _z => _z.v)).trans <|
  permzxy a b c (fun x y z => tr (y.k * (z.v * x.v)))
lemma wV2V0K2 : sym a b c (fun x y z => tr (z.v * (x.v * z.k))) = sym a b c (fun x y z => tr (x.k * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.k)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.k) (fun _x _y _z => _z.v)).trans <|
  permyzx a b c (fun x y z => tr (z.k * (z.v * x.v)))
lemma wV2V0U0 : sym a b c (fun x y z => tr (z.v * (x.v * x.u))) = sym a b c (fun x y z => tr (x.u * (y.v * x.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _x.u) (fun _x _y _z => _z.v)).trans <|
  permxzy a b c (fun x y z => tr (x.u * (z.v * x.v)))
lemma wV2V0U1 : sym a b c (fun x y z => tr (z.v * (x.v * y.u))) = sym a b c (fun x y z => tr (x.u * (y.v * z.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _y.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _y.u) (fun _x _y _z => _z.v)).trans <|
  permzxy a b c (fun x y z => tr (y.u * (z.v * x.v)))
lemma wV2V0U2 : sym a b c (fun x y z => tr (z.v * (x.v * z.u))) = sym a b c (fun x y z => tr (x.u * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.u)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.u) (fun _x _y _z => _z.v)).trans <|
  permyzx a b c (fun x y z => tr (z.u * (z.v * x.v)))
lemma wV2V0V0 : sym a b c (fun x y z => tr (z.v * (x.v * x.v))) = sym a b c (fun x y z => tr (x.v * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _x.v)).trans <|
  permxzy a b c (fun x y z => tr (x.v * (x.v * z.v)))
lemma wV2V0V1 : sym a b c (fun x y z => tr (z.v * (x.v * y.v))) = sym a b c (fun x y z => tr (x.v * (y.v * z.v))) :=
  permyzx a b c (fun x y z => tr (z.v * (x.v * y.v)))
lemma wV2V0V2 : sym a b c (fun x y z => tr (z.v * (x.v * z.v))) = sym a b c (fun x y z => tr (x.v * (x.v * y.v))) :=
  (sym_rot a b c (fun _x _y _z => _z.v) (fun _x _y _z => _x.v) (fun _x _y _z => _z.v)).trans <|
  (sym_rot a b c (fun _x _y _z => _x.v) (fun _x _y _z => _z.v) (fun _x _y _z => _z.v)).trans <|
  permyzx a b c (fun x y z => tr (z.v * (z.v * x.v)))
lemma wV2V1 : sym a b c (fun x y z => tr (z.v * y.v)) = sym a b c (fun x y z => tr (x.v * y.v)) :=
  permzyx a b c (fun x y z => tr (z.v * y.v))
lemma wV2V2 : sym a b c (fun x y z => tr (z.v * z.v)) = sym a b c (fun x y z => tr (x.v * x.v)) :=
  permyzx a b c (fun x y z => tr (z.v * z.v))

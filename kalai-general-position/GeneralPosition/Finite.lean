module

public import GeneralPosition.Range391375
public import GeneralPosition.Ones

@[expose] public section

namespace Cascade.Failure

open Scalar

theorem finite_excluded : Excluded 11 399999 := (join (join (join (join (join block11 block1033) (join block5292 (join block14961 block26926))) (join (join block32989 block35954) (join block40087 (join block45837 block51587)))) (join (join (join block57337 block63087) (join block68837 (join block74587 block80337))) (join (join block90219 (join block101719 block113219)) (join block124719 (join block136219 block147719))))) (join (join (join (join block159219 block170719) (join block182219 (join block193719 block205219))) (join (join block216719 (join block228219 block239719)) (join block251219 (join block262719 block274219)))) (join (join (join block285719 block297219) (join block308719 (join block319860 block329024))) (join (join block334774 (join block345375 block356875)) (join block368375 (join block379875 block391375))))))

theorem large {d r k : ℕ} (f : Failure d r k) : 400000 ≤ transverse f.X f.x := by
  by_contra! h
  exact finite_excluded d r k f f.transverse_ge_eleven (by omega)

end Cascade.Failure

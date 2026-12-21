module

public import DebSokal.Forward.Rows
public import DebSokal.Forward.Forms

/-!
# Verifying the polynomial expansion

Expand the reduced forward determinant by multilinearity and alternation. Collecting the
terms proves the equality with the declared coefficient series for arbitrary real
parameters and any list of factors.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Forward

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem startF (l : List ℝ) (y t : ℝ) :
    let n := l.length
    let f := Three.seed l
    let g := stepF n y f
    let h := stepF (n+1) (y+t) g
    let w := stepF (n+2) (y+2*t) h
    det f g h w = series l y t := by
  refine (rows l y t).trans ?_
  unfold series
  generalize frame l = X
  simp only [first,second,third,dadd1,dadd2,dadd3,dmul1,dmul2,dmul3,deq1,deq2,
    dswap12 (X 0) (X 4) (X 5),
    dswap23 (X 0) _ (X 4) (X 8),dswap23 (X 0) _ (X 4) (X 9),
    dswap23 (X 0) _ (X 4) (X 10),dswap23 (X 0) _ (X 8) (X 9),
    dswap23 (X 0) _ (X 8) (X 10),dswap23 (X 0) _ (X 9) (X 10),
    st,F01,F02,F03,F10,F11,F12,F13,F20,F21,F22,F23,F30,F31,F32,F33,F40,F41,F42,F50,F51,F60,
    eval,wedge,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
  funext i j k m
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul]
  ring

end DebSokal.Four

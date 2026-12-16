module

public import EK.Poly4
public import EK.BoxSound

@[expose] public section


namespace EK.Large
open EK.Finite
noncomputable section

def eval (v : Row) (p : Params ℚ) (mUpper wUpper : Bool) (a b t : ℝ) : ℝ :=
  let c := 1+(p.ec : ℝ)*a
  let V := a*(1-a)
  let main := c*c+((2*v.W : ℚ) : ℝ)*c+p.main0+p.mainA*a+p.mainT*t
  let wlin := (p.wl0 : ℝ)+((2*v.B : ℚ) : ℝ)*c+p.wlA*a+p.wlB*b
  let m := if mUpper then (p.mh0 : ℝ)+p.mhA*a+p.mhT*t else (p.ml : ℝ)*t
  let cov := m-a*c
  let part := main+((-2*v.C : ℚ) : ℝ)*m+p.pc*cov+p.pv*V
  let w := if wUpper then (p.wd : ℝ)*cov+p.we*V else (p.wu : ℝ)*cov+p.wv*V
  let val := part+p.extra*w+w*wlin+p.wq*(w*w)
  (-val)+(p.last0 : ℝ)+p.lastW*w

end
end EK.Large

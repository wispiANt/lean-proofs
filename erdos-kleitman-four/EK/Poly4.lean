module

public import EK.Params

@[expose] public section


namespace EK.Large
open Finite

def poly (v : Row) (p : Params Scalar) (mUpper wUpper : Bool) : Frac :=
  let o := Frac.lit 0
  let X := Frac.lit 1
  let Y := Frac.lit 5
  let Z := Frac.lit 25
  let base := (o+X)*(o+Y)
  let P := base*(o+Z)
  let b0 := o.scale v.lo + X.scale v.hi
  let b := b0*(o+Y)*(o+Z)
  let t0 := b0*Y
  let t := t0*(o+Z)
  let a := (p.a0.pack*base+(b0*(o+Y)).scale (276/100)+t0.scale (69/100))*o +
    (base.scale (1/2)+t0)*Z
  let c := P+p.ec.pack*a
  let V := a*(P+a.scale (-1))
  let P2 := P*P
  let P4 := P2*P2
  let main := c*c+(c*P).scale (2*v.W)+p.main0.pack*P2+p.mainA.pack*(a*P)+p.mainT.pack*(t*P)
  let wlin := (p.wl0.pack*P+c.scale (2*v.B)+p.wlA.pack*a+p.wlB.pack*b)*P
  let m := if mUpper then p.mh0.pack*P+p.mhA.pack*a+p.mhT.pack*t else p.ml.pack*t
  let cov := m*P+(a*c).scale (-1)
  let part := (main+(m*P).scale (-2*v.C)+p.pc.pack*cov+p.pv.pack*V)*P2
  let w := if wUpper then p.wd.pack*cov+p.we.pack*V else p.wu.pack*cov+p.wv.pack*V
  let val := part+p.extra.pack*(w*P2)+w*wlin+p.wq.pack*(w*w)
  val.scale (-1)+p.last0.pack*P4+p.lastW.pack*(w*P2)

def check (v : Row) (x : Rat) (m w : Bool) :=
  (poly v (Symbolic.params x v) m w).passes

end EK.Large

module

public import EK.ScalarData

@[expose] public section


namespace EK.Large
open Finite

structure Params (α : Type) where
  a0 : α
  ec : α
  main0 : α
  mainA : α
  mainT : α
  wl0 : α
  wlA : α
  wlB : α
  wq : α
  ml : α
  mh0 : α
  mhA : α
  mhT : α
  pc : α
  pv : α
  wu : α
  wv : α
  wd : α
  we : α
  extra : α
  last0 : α
  lastW : α

def Params.map {α β : Type} (f : α → β) (p : Params α) : Params β :=
  ⟨f p.a0, f p.ec, f p.main0, f p.mainA, f p.mainT, f p.wl0, f p.wlA, f p.wlB, f p.wq, f p.ml, f p.mh0, f p.mhA, f p.mhT, f p.pc, f p.pv, f p.wu, f p.wv, f p.wd, f p.we, f p.extra, f p.last0, f p.lastW⟩

def atRank (k x : Rat) (v : Row) : Params Rat :=
  let G : Rat := 515/1000
  let N := n k
  let d := (k-1)/(3*k)
  let u := d*(k-2)/(3*k-1)
  let kap := k*(N-k)/(N*(N-1))
  let kap1 := (k+1)*(N-k-1)/(N*(N-1))
  let (h3,h4,h22) := moment N k
  let (s3,s4,s22) := moment N (k+1)
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  let R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  let A2 := 3/5*(1-q)*v.B
  let A1 := R*k/(k+1)-2*v.tau*A2
  let z2 := A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  let z1 := -A1/3
  let poly := v.r^2-v.U*v.r+v.F
  let h := (z1-2*v.r*z2)/(2*poly*(v.U-2*v.r))
  let L := z2*v.r^2-z1*v.r-h*poly^2
  let quartic := v.B^2*h4+2*gamma k*h*s4
  let cubic := 2*v.B*(1+(k-1)/(3*k)+v.l)*h3+4*gamma k*h*v.U*s3+
    2*(G-1/(N*G))*quartic
  let j := 1/(N*G)
  let D0 := v.J^2/(2*v.B)-d
  let H := (v.C-(1-q)*(v.W-v.B*v.tau^2)-q*D0)/sig
  let variance := 2*k/(9*k-3)
  let wcoef := v.l^2+2*(1-D0)*v.l+2*v.J*H-2*R*d+2*v.B*v.W+
    (2*gamma k*h*(2*v.F+v.U^2)*kap1+quartic*(2/N-(G-j)^2))/kap
  let wquad := (2*gamma k*h*s22+v.B^2*h22)/kap^2
  let z := G-13/5*x
  let const := z*N*j^2+4*x*(3*k/N+j)^2
  ⟨A k,-E k,v.W^2+2*gamma k*h*v.F^2-quartic/N,
    D0^2+H^2-2*D0*v.W,2*gamma k*(A2*v.tau^2+L),
    wcoef,2*v.B*d,2*gamma k*A2*variance/kap,wquad,
    -3*gamma k/5,E k/6,1-2*E k/3,-2*E k/3,u-d,u*d,
    1/(1-u),-u/(1-u),1/(1- -d),- -d/(1- -d),
    (1-u)*(1+d),-cubic*const,-cubic*(z-2*j)/kap⟩

namespace Symbolic
open Scalar

def moments (j : Scalar) :=
  let a := j.divF .N
  let b := (a*(j-1)).scale (1/4) |>.divF .K
  let c' := (b*(j-2)).divF .P
  let d := (c'*(j-3)).divF .Q
  (a-3*b+2*c', a-7*b+12*c'-6*d, 3*(b-2*c'+d))

def params (x : Rat) (v : Row) : Params Scalar :=
  let k := rank
  let N := 4*k+1
  let G : Rat := 515/1000
  let e := (3*k+1).divF .K
  let γ := e*(e-1)
  let d := ((k-1).scale (1/3)).divF .K
  let u := (d*(k-2)).divF .T
  let ik := (4*N).divF .E
  let kap1 := ((k+1).scale (3/4)).divF .N
  let (h3,h4,h22) := moments k
  let (s3,s4,s22) := moments (k+1)
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  let R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  let A2 := 3/5*(1-q)*v.B
  let A1 := (k.scale R).divF .I - c (2*v.tau*A2)
  let variance := (k.scale (2/3)).divF .T
  let z2 := (c (1/9)-variance*((c 1).divF .I+(c (1/3)).divF .K)).scale A2
  let z1 := (-A1).scale (1/3)
  let poly := v.r^2-v.U*v.r+v.F
  let h := (z1-z2.scale (2*v.r)).scale (1/(2*poly*(v.U-2*v.r)))
  let L := z2.scale (v.r^2)-z1.scale v.r-h.scale (poly^2)
  let quartic := h4.scale (v.B^2)+2*γ*h*s4
  let j := (c (1/G)).divF .N
  let cubic := ((1+d+c v.l)*h3).scale (2*v.B)+(4*γ*h*s3).scale v.U+
    2*(c G-j)*quartic
  let D0 := c (v.J^2/(2*v.B))-d
  let H := (c (v.C-(1-q)*(v.W-v.B*v.tau^2))-D0.scale q).scale (1/sig)
  let wcoef := c (v.l^2)+(2*(1-D0)).scale v.l+H.scale (2*v.J)-d.scale (2*R)+c (2*v.B*v.W)+
    ((2*γ*h*kap1).scale (2*v.F+v.U^2)+quartic*((c 2).divF .N-(c G-j)*(c G-j)))*ik
  let wquad := (2*γ*h*s22+h22.scale (v.B^2))*ik*ik
  let z := G-13/5*x
  let l := (3*k).divF .N+j
  let const := (N*j*j).scale z+(l*l).scale (4*x)
  let iu := (3*k*(3*k-1)).divF .U
  let id' := (3*k).divF .P
  ⟨((7*k+1).scale (1/4)).divF .N,-e,
    c (v.W^2)+(2*γ*h).scale (v.F^2)-quartic.divF .N,
    D0*D0+H*H-2*D0.scale v.W,2*γ*(c (A2*v.tau^2)+L),
    wcoef,d.scale (2*v.B),(2*γ*variance*ik).scale A2,wquad,
    γ.scale (-3/5),e.scale (1/6),1-e.scale (2/3),e.scale (-2/3),u-d,u*d,
    iu,(-u)*iu,id',d*id',(1-u)*(1+d),-cubic*const,-cubic*(c z-2*j)*ik⟩

end Symbolic
end EK.Large

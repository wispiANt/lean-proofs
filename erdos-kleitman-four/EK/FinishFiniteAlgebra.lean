module

public import EK.FinishFiniteCore

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.FinishFinite
open EK.Refined EK.Finite EK.Finite.Box

/-- Abstract the row coefficients while checking the expansion. -/
def table (k G : ℚ) (v : Row) (d u kap kap1 h3 h4 h22 s3 s4 s22 R A2 h L D0 H variance : ℚ)
    (a b t : ℝ) : Data :=
  let N := n k
  let quartic := v.B^2*h4+2*gamma k*h*s4
  let raw := 2*v.B*(1+d+v.l)*h3+4*gamma k*h*v.U*s3
  let j := 1/(N*G)
  let wcoef : ℚ := v.l^2+2*(1-D0)*v.l+2*v.J*H-2*R*d+2*v.B*v.W+
    (2*gamma k*h*(2*v.F+v.U^2)*kap1+quartic*(2/N-(G-j)^2))/kap
  let wquad : ℚ := (2*gamma k*h*s22+v.B^2*h22)/kap^2
  let c := 1 + ((-E k : ℚ) : ℝ)*a
  let main := c*c + ((2*v.W : ℚ) : ℝ)*c + ofQ (v.W^2+2*gamma k*h*v.F^2-quartic/N) +
    ofQ (D0^2+H^2-2*D0*v.W)*a + ofQ (2*gamma k*(A2*v.tau^2+L))*t
  let wlin := (wcoef : ℝ) + ofQ (2*v.B)*c + ofQ (2*v.B*d)*a + ofQ (2*gamma k*A2*variance/kap)*b
  ⟨k,G,d,u,kap,raw,quartic,wquad,v.C,a,c,main,wlin⟩

def expanded (v : Row) (d u R A2 h L D0 H variance γ c a b t m w S₂ L₃ L₄ Z₂ Z₃ Z₄ : ℝ) :=
  let B₂ := c^2+(u-d)*(m-a*c)+u*d*a*(1-a)+(1-u)*(1+d)*w
  let cost := (A2*(v.tau:ℝ)^2+L)*t+A2*variance*S₂*b+h*(Z₄+2*(v.U:ℝ)*Z₃+(2*(v.F:ℝ)+(v.U:ℝ)^2)*Z₂+(v.F:ℝ)^2)
  B₂+2*(v.W:ℝ)*c+(v.W:ℝ)^2+a*(D0^2+H^2-2*D0*(v.W:ℝ))-2*(v.C:ℝ)*m
    +((v.l:ℝ)^2+2*(1-D0)*(v.l:ℝ)+2*(v.J:ℝ)*H-2*R*d+2*(v.B:ℝ)*(c+d*a+(v.W:ℝ)))*w
    +2*(v.B:ℝ)*(1+d+(v.l:ℝ))*L₃+(v.B:ℝ)^2*L₄+2*γ*cost

set_option maxHeartbeats 1400000 in
theorem expansion (k G : ℚ) (v : Row)
    (d u kap kap1 h3 h4 h22 s3 s4 s22 R A2 h L D0 H variance : ℚ)
    (a b t m w S₂ S₃ S₄ : ℝ) (hp : 0 < (kap:ℝ)) (hw : w = (kap:ℝ)*S₂) :
    full (table k G v d u kap kap1 h3 h4 h22 s3 s4 s22 R A2 h L D0 H variance a b t)
      m w S₂ S₃ S₄ =
    expanded v d u R A2 h L D0 H variance (gamma k) (1-(E k:ℝ)*a) a b t m w S₂
      (h3*S₃) (h22*S₂^2+h4*S₄) (kap1*S₂) (s3*S₃) (s22*S₂^2+s4*S₄) := by
  dsimp only [full,table,Data.j,expanded,ofQ]
  push_cast
  generalize (n k:ℝ) = N
  generalize (E k:ℝ) = e
  generalize (gamma k:ℝ) = g
  generalize (G:ℝ) = z
  generalize 1/(N*z) = j
  rw [hw]
  field_simp
  ring

end EK.FinishFinite

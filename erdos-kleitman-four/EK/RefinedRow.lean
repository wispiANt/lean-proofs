module

public import EK.RefinedReduction
public import EK.Finite

@[expose] public section


namespace EK.Refined
open EK.Finite

/-- Turn the exact sign certificate for a table row into the real quartic
majorant, together with the three signs required for moment reduction. -/
theorem row {k G : ℚ} {v : Row} (hs : signs k G v = true) :
  let N := n k
  let h3 := (moment N k).1
  let h4 := (moment N k).2.1
  let h22 := (moment N k).2.2
  let s3 := (moment N (k+1)).1
  let s4 := (moment N (k+1)).2.1
  let s22 := (moment N (k+1)).2.2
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
  (∀ z : ℝ, (z2 : ℝ)*z^2 + z1*z ≤ (L : ℝ) + h*(z^2 + v.U*z + v.F)^2) ∧
    (quartic : ℝ) < 0 ∧ 0 < (cubic : ℝ) ∧
    0 < ((2*gamma k*h*s22+v.B^2*h22 : ℚ) : ℝ) := by
  intro N h3 h4 h22 s3 s4 s22 q sig R A2 A1 z2 z1 poly h L quartic cubic
  have cert : 0 < R ∧ 0 < A2 ∧ 0 < h ∧ h*v.F^2+L > h*v.r^2*(v.U-v.r)^2 ∧
      quartic < 0 ∧ 0 < cubic ∧ 0 < 2*gamma k*h*s22+v.B^2*h22 := of_decide_eq_true hs
  obtain ⟨_,_,hh,hc,h4',h3',hq⟩ := cert
  refine ⟨?_, by exact_mod_cast h4', by exact_mod_cast h3', by exact_mod_cast hq⟩
  intro z
  refine quartic_ratio (r := (v.r:ℝ)) (by exact_mod_cast hh) (by exact_mod_cast hc) ?_ ?_ z
  · unfold L poly
    push_cast
    rfl
  · unfold h poly
    push_cast
    rfl

end EK.Refined

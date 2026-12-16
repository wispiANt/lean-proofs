module

public import EK.LargeRows
public import EK.Finite
public import EMC.CertificatePoly

@[expose] public section


/-! Uniform sign checks for all ranks at least 64.
The variable of the integer polynomials is k - 64. -/
namespace EK.Large
open EK.Finite

namespace Check
open EMC.Cert.Poly
noncomputable section
abbrev Expr := EMC.Cert.Poly.E

def atom (x : ℚ) : Expr :=
  ⟨fun _ => x, [x.num], [x.den], true, by
    intro z _ _
    have hd := x.den_pos
    simp [ev, Rat.cast_def, hd]⟩

def negDiv (a b : Expr) : Expr :=
  { (-a) / (-b) with
    val := fun z => a.val z / b.val z
    sound := by
      intro z hz hok
      have e := ((-a)/(-b)).sound z hz hok
      change _ ∧ (-a.val z)/(-b.val z) = _ at e
      rwa [neg_div_neg_eq] at e }

def moments (n j : Expr) :=
  let a := j/n
  let b := a*(j-1)/(n-1)
  let c := b*(j-2)/(n-2)
  let d := c*(j-3)/(n-3)
  (a-3*b+2*c, a-7*b+12*c-6*d, 3*(b-2*c+d))

def check (v : Row) : Bool :=
  let k : Expr := 64+var
  let N := 4*k+1
  let G : Expr := 515/1000
  let e := (3*k+1)/k
  let γ := e*(e-1)
  let (h3,h4,h22) := moments N k
  let (s3,s4,s22) := moments N (k+1)
  let M := atom v.M
  let B := atom v.B
  let r := atom v.r
  let U := atom v.U
  let F := atom v.F
  let q := -2*M/(1+M*M)
  let sig := (1-M*M)/(1+M*M)
  let R := (1-q)*(atom v.l+2*B*atom v.tau)+sig*atom v.J
  let A2 := 3/5*(1-q)*B
  let A1 := R*k/(k+1)-2*atom v.tau*A2
  let z2 := A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  let z1 := -A1/3
  let poly := sq r-U*r+F
  let h := negDiv (z1-2*r*z2) (2*poly*(U-2*r))
  let L := z2*sq r-z1*r-h*sq poly
  let quartic := sq B*h4+2*γ*h*s4
  let cubic := 2*B*(1+(k-1)/(3*k)+atom v.l)*h3+4*γ*h*U*s3+
    2*(G-1/(N*G))*quartic
  lt 0 R && lt 0 A2 && lt 0 h && lt (h*sq r*sq (U-r)) (h*sq F+L) &&
    lt quartic 0 && lt 0 cubic && lt 0 (2*γ*h*s22+sq B*h22)

set_option maxHeartbeats 1500000 in
theorem transfer (v : Row) (hv : check v) (r : ℚ) (hr : 0 ≤ r) :
    signs (64+r) (515/1000) v = true := by
  simp only [check, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩,e₅⟩,e₆⟩,e₇⟩ := hv
  have hz : (0:ℝ) ≤ r := by exact_mod_cast hr
  dsimp only [signs, moment, n, gamma, EK.Finite.E]
  apply decide_eq_true
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
  · exact lt_sound e₁ hz
  · exact lt_sound e₂ hz
  · exact lt_sound e₃ hz
  · exact lt_sound e₄ hz
  · exact lt_sound e₅ hz
  · exact lt_sound e₆ hz
  · exact lt_sound e₇ hz

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check_all : rows.all check := by decide +kernel

end
end Check

theorem signs_all (k : ℕ) (hk : 64 ≤ k) : rows.all (signs k (515/1000)) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  have h := Check.transfer v (List.all_eq_true.mp Check.check_all v hv)
    ((k:ℚ)-64) (sub_nonneg.mpr (by exact_mod_cast hk))
  rwa [add_sub_cancel] at h

end EK.Large

module
public import Critical.One
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory ProbabilityTheory
namespace Critical.Edge
variable {q h u z x y j B : ℝ} {n : ℕ}

def V (q : ℝ) := q*(1-q)
def D (q : ℝ) := 1-2*q
def K (q z : ℝ) := 1/2 + D q/6*(1-z^2)
def target (q h z : ℝ) := Φ z + h*φ z*K q z
def ratio (j y : ℝ) := (Φ y-j)/φ y

theorem ratio_deriv (j y : ℝ) : HasDerivAt (ratio j) (1+y*ratio j y) y := by
  have d := ((Phi_deriv y).sub_const j).div (phi_deriv y) (phi_pos y).ne'
  convert d using 1 <;> try rfl
  unfold ratio
  have := phi_pos y
  field_simp
  ring

theorem ratio_bound (B : ℝ) {y} (hy : y ≤ B) : |ratio 0 y| ≤ ratio 0 B := by
  have d : StrictMono (ratio 0) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(ratio_deriv 0 x).deriv,ratio,sub_zero,← mul_div_assoc]
    have := phi_pos x
    field_simp
    linarith [mills x]
  have u : 0 < ratio 0 y := div_pos (sub_pos.mpr (Phi_mem y).1) (phi_pos _)
  rw [abs_of_pos u]
  exact d.monotone hy

theorem phi_neg (x : ℝ) : φ (-x) = φ x := by simp [phi_formula]

theorem ratio_right (B : ℝ) {y} (hy : -B ≤ y) : |ratio 1 y| ≤ ratio 0 B := by
  rw [show ratio 1 y = -ratio 0 (-y) by
    rw [ratio,ratio,phi_neg,sub_zero,← neg_div]; congr 1; linarith [Phi_symm y],abs_neg]
  exact ratio_bound _ (by linarith)

def P (q z y : ℝ) := -D q*(y^3/3 + z*y^2/2 - z^3/6) - (1-q)*(y+z)
def Q (q z y : ℝ) := -D q*y^2/3 - D q*z*y/2 + D q/3 - (1-q)
def P' (q z y : ℝ) := -D q*(y^2 + z*y) - (1-q)
def Q' (q z y : ℝ) := -2*D q*y/3 - D q*z/2
def constant (q z : ℝ) := -z/2 + D q*z^3/6
def adjust (q z y m : ℝ) := P q z y * m + Q q z y
def adjust' (q z y m : ℝ) := P' q z y*m + P q z y*(1+y*m) + Q' q z y
def test (q h z j y : ℝ) := ratio j y + h*adjust q z y (ratio j y)
def test' (q h z j y : ℝ) := 1+y*ratio j y + h*adjust' q z y (ratio j y)

theorem P_deriv (q z y : ℝ) : HasDerivAt (P q z) (P' q z y) y := by
  have a := hasDerivAt_id' y
  convert (((((a.pow 3).div_const 3).add (((a.pow 2).const_mul z).div_const 2)).sub_const
    (z^3/6)).const_mul (-D q)).sub ((a.add_const z).const_mul (1-q)) using 1 <;> try rfl
  unfold P'; ring

theorem Q_deriv (q z y : ℝ) : HasDerivAt (Q q z) (Q' q z y) y := by
  have a := hasDerivAt_id' y
  convert ((((((a.pow 2).const_mul (-D q)).div_const 3).sub
    ((a.const_mul (D q*z)).div_const 2)).add_const (D q/3)).sub_const (1-q)) using 1 <;> try rfl
  unfold Q'; ring

theorem test_deriv (q h z j y : ℝ) : HasDerivAt (test q h z j) (test' q h z j y) y :=
  (ratio_deriv j y).add ((((P_deriv q z y).mul (ratio_deriv j y)).add (Q_deriv q z y)).const_mul h)

theorem join (q h z : ℝ) :
    target q h z * test q h z 0 (-z) = (target q h z-1)*test q h z 1 (-z) := by
  have a : P q z (-z) = 0 := by unfold P; ring
  have b : Q q z (-z) = -K q z := by unfold Q K D; ring
  simp only [test,adjust,a,b,zero_mul,zero_add,ratio,phi_neg,show Φ (-z) = 1-Φ z by linarith [Phi_symm z]]
  unfold target
  have := phi_pos z
  field_simp
  ring

def op (q h x y f df : ℝ) := x*(1-x)/V q*df + (-y+h*(1-x))*f
def rem (q h z y m : ℝ) :=
  -V q*(y+z)^2*(1+y*m) - V q*(y+z)*m +
  (D q*(y+z)-h*V q*(y+z)^2)*adjust' q z y m +
  ((1-q)-h*V q*(y+z))*adjust q z y m

theorem operator_identity (q h z j y : ℝ) (v : 0 < V q)
    (e : x = q+V q*h*(y+z)) :
    op q h x y (test q h z j y) (test' q h z j y) =
      1+h*constant q z + h^2*rem q h z y (ratio j y) := by
  have b : x*(1-x)/V q = 1+h*(D q*(y+z)-h*V q*(y+z)^2) := by
    rw [e,div_eq_iff v.ne']
    unfold V D; ring
  have a : adjust' q z y (ratio j y) + D q*(y+z)*(1+y*ratio j y) +
      (1-q)*ratio j y - y*adjust q z y (ratio j y) = constant q z := by
    unfold adjust' adjust P Q P' Q' constant D
    ring
  rw [op,b,e,test,test',rem,← a]
  ring
end Critical.Edge

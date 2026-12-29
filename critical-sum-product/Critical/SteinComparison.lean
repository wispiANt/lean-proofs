module
public import Critical.SteinFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory ProbabilityTheory
namespace Critical.Edge
variable {q h u z x y j B : ℝ} {n : ℕ}

variable {v C a : ℝ}

def Bound (B C : ℝ) :=
  ∀ x : Box B, |(target x.q x.h x.z-x.j)*rem x.q x.h x.z x.y x.m| ≤ C*W x.y^6

def proofFn (q h z j C a y : ℝ) :=
  a*(target q h z-j)*test q h z j y + 2*h^2*C*y^5
def proofD (q h z j C a y : ℝ) :=
  a*(target q h z-j)*test' q h z j y + 2*h^2*C*(5*y^4)
def rate (q h z j C a v : ℝ) :=
  a*(target q h z-j)*(1+h*constant q z)+h^2*C*budget v

theorem proof_deriv (q h z j C a y : ℝ) :
    HasDerivAt (proofFn q h z j C a) (proofD q h z j C a y) y := by
  have f := ((hasDerivAt_id' y).pow 5).const_mul (2*h^2*C)
  simpa only [mul_one,Nat.cast_ofNat,Nat.reduceSub] using!
    ((test_deriv q h z j y).const_mul (a*(target q h z-j))).add f

theorem signed_bound (s : Scale n u q h z) (l : v ≤ V q) (hv : 0 < v) (hh : |h| ≤ 1)
    (hz : |z| ≤ B) (c : 0 ≤ C) (f : Bound B C) (ha : |a| = 1) (hj : |j| ≤ 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (y : ℝ) (e : x = q+V q*h*(y+z))
    (m : |ratio j y| ≤ ratio 0 B) :
    op q h x y (proofFn q h z j C a y) (proofD q h z j C a y) ≤ rate q h z j C a v := by
  have b : a*((target q h z-j)*rem q h z y (ratio j y)) ≤ C*W y^6 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,ha,one_mul]
    exact f ⟨q,h,z,y,ratio j y,j,s.hq,hh,hz,m,hj⟩
  have r : op q h x y (proofFn q h z j C a y) (proofD q h z j C a y) =
      a*(target q h z-j)*op q h x y (test q h z j y) (test' q h z j y) +
      2*h^2*C*op q h x y (y^5) (5*y^4) := by unfold op proofFn proofD; ring
  rw [r,operator_identity _ _ _ _ _ s.positive e,rate]
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg h),
    mul_le_mul_of_nonneg_left (barrier hv l hh hx y) (mul_nonneg (sq_nonneg h) c)]

theorem compare_interval (s : Scale n u q h z) (l : v ≤ V q) (hv : 0 < v) (hh : |h| ≤ 1)
    (hz : |z| ≤ B) (c : 0 ≤ C) (f : Bound B C) (ha : |a| = 1) (hj : |j| ≤ 1)
    {b d : ℝ} (lb : 0 ≤ b) (bd : b ≤ d) (ud : d ≤ 1)
    (m : ∀ x ∈ Set.Ioo b d, |ratio j (coord n u h x)| ≤ ratio 0 B) :
    flux n u h (proofFn q h z j C a) d - flux n u h (proofFn q h z j C a) b ≤
      rate q h z j C a v*(F n b u-F n d u) := by
  let g := fun x => -(flux n u h (proofFn q h z j C a) x + rate q h z j C a v*F n x u)
  have y : 0 < u+1 := by linarith [s.hu]
  have w := sub_pos.mpr s.hv
  have t : MonotoneOn g (Set.Icc b d) := by
    have k : Continuous (proofFn q h z j C a) :=
      continuous_iff_continuousAt.mpr fun _ => (proof_deriv _ _ _ _ _ _ _).continuousAt
    have p : Continuous (fun x => F n x u) := Gap.tail_cont y w
    have e (x) (hx : x ∈ Set.Ioo b d) : ∃ r, HasDerivAt g r x ∧ 0 ≤ r := by
      have hx' : x ∈ Set.Ioo (0:ℝ) 1 := ⟨lb.trans_lt hx.1,hx.2.trans_le ud⟩
      have u' := s.flux_deriv hx' (proof_deriv q h z j C a _)
      refine ⟨_,(u'.add ((Gap.tail_deriv y w hx').const_mul (rate q h z j C a v))).neg,?_⟩
      have z' := signed_bound s l hv hh hz c f ha hj hx' _ (s.x_eq x) (m x hx)
      linarith only [mul_le_mul_of_nonneg_left z' (pdf_nonneg y w x)]
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (((s.flux_cont k).add (p.const_mul _)).neg.continuousOn) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,r,_⟩ := e x hx
      exact r.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    obtain ⟨_,r,z'⟩ := e x hx
    rwa [r.deriv]
  have b' := t (Set.left_mem_Icc.mpr bd) (Set.right_mem_Icc.mpr bd) bd
  unfold g at b'
  linarith
end Critical.Edge

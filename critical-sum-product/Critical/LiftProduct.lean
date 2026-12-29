module
public import Critical.LiftError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem row_error (hp : Parameters p) (t : ℕ) (C : Table r k) (hn : 0 < n) (i) :
    |row (p i) (C i)-μ (p i) (lift p t C n i)| ≤ allowance (p i) r t/√n := by
  rw [row_sum,← mass_dual (p i),mass_split (k:=k),← sum_sub_distrib]
  simp only [lift_fiber,← mul_sub]
  have w : ∑ A : PointSet k, atomMass (1-p i) A = 1 := mass_univ _ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ A : PointSet k, atomMass (1-p i) A * (allowance (p i) r t/√n) := by
      apply sum_le_sum
      intro A _
      have f : 0 < atomMass (1-p i) A := wt_pos (hp.omit i) k A.card
      rw [abs_mul,abs_of_pos f]
      exact mul_le_mul_of_nonneg_left (cell_error (hp.valid i) hn r t _) f.le
    _ = _ := by rw [← sum_mul,w,one_mul]

theorem lift_error (hp : Parameters p) (t : ℕ) (C : Table r k) (hn : 0 < n) :
    |value p C - score p (lift p t C n)| ≤ (∑ i, allowance (p i) r t)/√n := by
  have a (i) : row (p i) (C i) ∈ Set.Icc (0:ℝ) 1 := by
    rw [row_sum]
    exact Cert.avg_mem (hp.omit i) (f := probs p C i)
      fun A => ⟨(probs_cube p C).1 i A,(probs_cube p C).2 i A⟩
  have b (i) := mass_mem (hp.valid i) (lift p t C n i)
  rw [sum_div,abs_le,neg_le,neg_sub]
  constructor
  · refine (Cert.prod_abs_error b a).trans (sum_le_sum fun i _ => ?_)
    rw [abs_sub_comm]
    exact row_error hp t C hn i
  · exact (Cert.prod_abs_error a b).trans (sum_le_sum fun i _ => row_error hp t C hn i)
end Critical.Berry

module
public import Critical.LiftProduct
public import Critical.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

open Cert
variable {N : ℕ}

theorem winner (hp : Parameters p) (t k N : ℕ) :
    ∃ X : Cells r k, Grid p N X ∧ Feasible t (toTable p X) ∧
      value p (toTable p X) = gridL p t k N := by
  have e (X : Cells r k) (g : Grid p N X) : value p (toTable p X) = objective p X := by
    rw [← objective_probs,probs_table hp g.cube]
  rcases (best_spec p N (tests (k := k) p t)).1 with a|⟨X,⟨v,w⟩,a⟩
  · have b : Grid p N (0 : Cells r k) := fun _ _ => mem_insert_self ..
    have f := probs_tests hp (blank_feasible hp t k)
    have u : tests p t (0 : Cells r k) := f
    refine ⟨0,b,tests_table hp b.cube u,?_⟩
    rw [e _ b]
    apply le_antisymm (best_bound p b u)
    rw [a]
    exact prod_nonneg fun i _ => (avg_mem (hp.omit i) (f := fun _ : PointSet k => 0)
      fun _ => ⟨le_rfl,zero_le_one⟩).1
  exact ⟨X,v,tests_table hp v.cube w,(e _ v).trans a⟩

theorem grid_rule (hp : Parameters p) (t₁ k : ℕ) (hn : 0 < n) (hN : 0 < N) :
    ∃ X : Cells r k, Grid p N X ∧ Feasible t₁ (toTable p X) ∧
      value p (toTable p X) = gridL p t₁ k N ∧ Cross t₁ (lift p t₁ (toTable p X) n) ∧
      M p t₁ - score p (lift p t₁ (toTable p X) n) ≤
        error p k + Cert.E p N + (∑ i, allowance (p i) r t₁)/√n := by
  obtain ⟨X,g,f,e⟩ := winner hp t₁ k N
  refine ⟨X,g,f,e,lift_cross hp f n,?_⟩
  linarith only [e,(abs_le.mp (lift_error hp t₁ (toTable p X) hn)).2,
    (grid_error hp t₁ k hN).2,M_le_L_error hp t₁ k]

theorem grid_rate (hp : Parameters p) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      error p (n/2) + Cert.E p ⌈√(n:ℝ)⌉₊ +
        (∑ i, allowance (p i) r t)/√((n-n/2:ℕ):ℝ) ≤ C/√n := by
  obtain ⟨B,b,d⟩ := error_rate hp
  let f := fun i => 1/(σ (p i)*√(2*π))+σ (p i)*φ 0
  have h (i) : 0 ≤ f i := by
    have := sigma_pos (hp.valid i)
    have := phi_pos 0
    unfold f; positivity
  let T := ∑ i, allowance (p i) r t
  have y : 0 ≤ T := sum_nonneg fun i _ => allowance_pos (hp.valid i) _ _
  refine ⟨2*B+(∑ i, f i)+2*T,add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun i _ => h i)) (by positivity),
    fun n hn => ?_⟩
  have a : 0 < √(n:ℝ) := by positivity
  have l := Nat.le_ceil (√(n:ℝ))
  have m : 0 < ⌈√(n:ℝ)⌉₊ := by exact_mod_cast (a.trans_le l)
  have u (z : ℝ) (hz : 0 ≤ z) (k : ℕ) (g : n ≤ 4*k) : z/√k ≤ 2*z/√n := by
    have o : 0 < k := by omega
    have w : √(n:ℝ) ≤ 2*√k := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity),
        sq_sqrt (by positivity)]
      have : (n:ℝ) ≤ 4*k := by exact_mod_cast g
      linarith
    rw [div_le_div_iff₀ (by positivity) a]
    linarith [mul_le_mul_of_nonneg_left w hz]
  rw [add_div,add_div,show (∑ i, f i)/√n = ∑ i, f i/√n by rw [sum_div]]
  exact add_le_add (add_le_add ((d _ (by omega)).trans (u B b.le _ (by omega)))
    (sum_le_sum fun i _ => (mesh_rate (hp.valid i) m).trans
      (div_le_div_of_nonneg_left (h i) a l))) (u T y (n-n/2) (by omega))
end Critical.Berry

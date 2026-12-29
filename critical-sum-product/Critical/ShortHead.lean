module
public import Critical.HeadSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {k : ℕ} {x C ρ K : ℝ} {f : PointSet k → ℝ}

theorem small_atom_depth (u : 0 < C) (v : 0 < ρ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {x : ℝ} {k : ℕ}, 0 < x → x ≤ 1/2 →
      x^k ≤ C*β ε → length x ε ≤ k+ρ*scale ε := by
  have a : Tendsto (fun t => ρ*t*exp (-(ρ*t))) atTop (𝓝 0) := by
    simpa only [pow_one,id_eq,Function.comp_def] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop v)
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (a.eventually (gt_mem_nhds (show 0 < ρ/C^2 by positivity)))]
    with ε he m g
  intro x k hx l b
  have z : 0 < ε := he
  have w : 0 < scale ε := by linarith
  have e : C^2*scale ε ≤ exp (ρ*scale ε) := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by positivity)] at g
    apply le_of_mul_le_mul_left _ v; linarith
  have d := pow_le_pow_left₀ (pow_pos hx k).le b 2
  rw [mul_pow,β,sq_sqrt (by positivity)] at d
  have q := d.trans (show C^2*(ε*scale ε) ≤ ε*exp (ρ*scale ε) by
    linarith only [mul_le_mul_of_nonneg_left e z.le])
  have y := log_le_log (by positivity) q
  rw [log_pow,log_pow,log_mul z.ne' (exp_pos _).ne',log_exp] at y
  push_cast at y
  have t : 1 ≤ 2*(-log x) := by linarith [log_le_sub_one_of_pos hx]
  rw [length,div_le_iff₀ (by linarith : 0 < 2*(-log x))]
  have j := mul_le_mul_of_nonneg_left t (mul_pos v w).le
  unfold scale at *
  linarith only [y,j]

theorem minority_atom (hx : 0 < x) (l : x ≤ 1/2) (b : ∀ A, f A ∈ Set.Icc (0:ℝ) 1)
    (A : PointSet k) : x^k*minor (f A) ≤ lossV x f := by
  have a (B : PointSet k) := atom_min hx le_rfl (show x ≤ 1-x by linarith) B
  exact (mul_le_mul_of_nonneg_right (a A) (minor_mem (b A)).1).trans
    (single_le_sum (f := fun B => atomMass x B*minor (f B))
      (fun B _ => mul_nonneg ((pow_pos hx _).le.trans (a B)) (minor_mem (b B)).1) (mem_univ A))

theorem short_head (u : 0 < C) (v : 0 < ρ) (_t : 0 < K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {x : ℝ} {k : ℕ} {f : PointSet k → ℝ},
      0 < x → x ≤ 1/2 → (∀ A, f A ∈ Set.Icc (0:ℝ) 1) → lossV x f ≤ C*β ε →
      k+ρ*scale ε < length x ε → K*lossV x f ≤ lossW x ε f := by
  filter_upwards [small_atom_depth (mul_pos u (exp_pos (K^2))) v,
    scale_top.eventually (eventually_ge_atTop (K^2))] with ε g z
  intro x k f hx l b h d
  unfold lossV lossW
  rw [← mean_mul]
  apply mean_mono (show x ∈ Set.Ioo (0:ℝ) 1 from ⟨hx,by linarith⟩)
  intro A
  have m := (minor_mem (b A)).1
  unfold H J
  rcases m.eq_or_lt with e|a
  · simp [← e]
  have y : minor (f A) ≤ exp (-(K^2)) := by
    by_contra! w
    apply d.not_ge
    apply g hx l
    rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _)] at w
    have j := (minority_atom hx l b A).trans h
    linarith only [mul_le_mul_of_nonneg_left w.le (pow_pos hx k).le,
      mul_le_mul_of_nonneg_right j (exp_pos (K^2)).le]
  have q := log_le_log a y
  rw [log_exp] at q
  refine le_min ?_ (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by linarith)) a.le)
  rw [mul_comm (minor _)]
  exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by linarith)) a.le
end Critical.TwoRow

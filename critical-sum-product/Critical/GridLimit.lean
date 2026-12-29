module
public import Critical.GridTable
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

open ProbabilityTheory
def base (p : Fin r → ℝ) := ⨅ i, min (p i) (1-p i)
def budget (p : Fin r → ℝ) (k N : ℕ) := error p k + E p N

theorem base_pos (hp : Parameters p) : 0 < base p := by
  let _ : Nonempty (Fin r) := ⟨⟨0,by have := hp.rows; omega⟩⟩
  obtain ⟨i,_,g⟩ := exists_min_image univ (fun i => min (p i) (1-p i)) univ_nonempty
  exact (lt_min (hp.valid i).1 (hp.omit i).1).trans_le (le_ciInf fun j => g j (mem_univ _))

theorem base_atom (hp : Parameters p) (i) (A : PointSet k) :
    base p ^ k ≤ atomMass (1-p i) A := by
  have g : base p ≤ min (p i) (1-p i) :=
    ciInf_le (f := fun j => min (p j) (1-p j)) (Set.finite_range _).bddBelow i
  have w := (base_pos hp).le
  unfold atomMass
  rw [sub_sub_cancel]
  conv_lhs => rw [← Nat.add_sub_of_le (card_finset_fin_le A),pow_add]
  exact mul_le_mul (pow_le_pow_left₀ w (g.trans (min_le_right _ _)) _)
    (pow_le_pow_left₀ w (g.trans (min_le_left _ _)) _) (pow_nonneg w _)
    (pow_nonneg (hp.omit i).1.le _)

theorem error_min (hp : Parameters p) (k : ℕ) : ∃ i, window (r-1) k (1-p i) = error p k := by
  let _ : Nonempty (Fin r) := ⟨⟨0,by have := hp.rows; omega⟩⟩
  obtain ⟨i,_,g⟩ := exists_min_image univ (fun j => window (r-1) k (1-p j)) univ_nonempty
  exact ⟨i,le_antisymm (le_ciInf fun j => g j (mem_univ _))
    (ciInf_le (f := fun j => window (r-1) k (1-p j)) (Set.finite_range _).bddBelow i)⟩

theorem budget_limit (hp : Parameters p) :
    Tendsto (fun n => budget p n n) atTop (𝓝 0) := by
  let i : Fin r := ⟨0,by have := hp.rows; omega⟩
  have a : Tendsto (error p) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => ?_) (window_limit (hp.omit i) (r-1))
    · obtain ⟨j,e⟩ := error_min hp k
      exact e ▸ window_nonneg (hp.omit j) (r-1) k
    exact ciInf_le (f := fun j => window (r-1) k (1-p j)) (Set.finite_range _).bddBelow i
  have b (j : Fin r) (_ : j ∈ univ) : Tendsto (mesh (p j)) atTop (𝓝 0) := by
    have s := sigma_pos (hp.valid j)
    have d : Tendsto (fun n : ℕ => 1/((n:ℝ)*σ (p j)*√(2*π))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.atTop_mul_const s).atTop_mul_const (by positivity))
    have f : Tendsto Φ atBot (𝓝 0) := tendsto_cdf_atBot _
    have h : Tendsto (fun n : ℕ => -(n:ℝ)/σ (p j)) atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_div_const s)
    unfold mesh
    simpa only [zero_add,Function.comp_def] using d.add (f.comp h)
  simpa only [budget,E,sum_const_zero,zero_add] using a.add (tendsto_finsetSum univ b)
end Critical.Cert

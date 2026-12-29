module
public import Critical.RoundValue
public import Critical.BiasCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {k : ℕ} {x y α : ℝ} {f : PointSet k → ℝ}

def mean (x : ℝ) (f : PointSet k → ℝ) := ∑ A, atomMass x A*f A

theorem mean_compl (x : ℝ) (f : PointSet k → ℝ) :
    mean x (fun A => f Aᶜ) = avg x f := by
  unfold mean avg
  apply Fintype.sum_equiv (show PointSet k ≃ PointSet k from ⟨(fun A => Aᶜ),(fun A => Aᶜ),compl_compl,compl_compl⟩)
  intro A
  simp [atomMass,Finset.card_compl,Nat.sub_sub_self (show A.card ≤ k by simpa using card_le_univ A),
    mul_comm]

theorem mean_const (x c : ℝ) : mean x (fun _ : PointSet k => c) = c := by
  unfold mean
  rw [← sum_mul,show ∑ A : PointSet k, atomMass x A = 1 from mass_univ x k,one_mul]

theorem mean_bias (ha : 0 < α) (h : α ≤ x) (l : x < y) (u : y ≤ 3/4)
    (b : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) :
    |mean y f-mean x f| ≤ (y-x)*(2*√k/α) := by
  have bound (v w : ℝ) : ∃ D : Family k, mean v f-mean w f ≤ μ v D-μ w D := by
    let D := univ.filter fun A : PointSet k => atomMass w A ≤ atomMass v A
    refine ⟨D,?_⟩
    change _ ≤ (∑ A ∈ D, atomMass v A) - ∑ A ∈ D, atomMass w A
    unfold mean D
    rw [← sum_sub_distrib,← sum_sub_distrib,sum_filter]
    apply sum_le_sum
    intro A _
    rw [← sub_mul]
    split_ifs with e
    · exact mul_le_of_le_one_right (sub_nonneg.mpr e) (b A).2
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge e)) (b A).1
  obtain ⟨D,d⟩ := bound y x
  obtain ⟨E,e⟩ := bound x y
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp (bias_cost ha h l u E)).1],
    d.trans (abs_le.mp (bias_cost ha h l u D)).2⟩

theorem mean_bias_small (ha : 0 < α) {η : ℝ} (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {x : ℝ} {f : PointSet k → ℝ},
      x ∈ Set.Icc α (1/2:ℝ) → (k:ℝ) ≤ 10*scale ε → (∀ A, f A ∈ Set.Icc (0:ℝ) 1) →
      |mean (x+ε) f-mean x f| ≤ η*(ε*scale ε) := by
  filter_upwards [small_eventually ha,scale_top.eventually
    (eventually_ge_atTop (40/(η*α)^2))] with ε s t
  intro k x f hx z b
  have e := s.pos
  have y : x+ε ≤ 3/4 := by nlinarith [hx.2,s.root,sq_sqrt e.le,sqrt_nonneg ε]
  refine (mean_bias ha hx.1 (lt_add_of_pos_right x e) y b).trans ?_
  rw [add_sub_cancel_left,mul_left_comm η]
  apply mul_le_mul_of_nonneg_left _ e.le
  rw [div_le_iff₀ ha]
  have g : 0 < scale ε := by linarith [s.low]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  linarith only [z,mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp t) g.le]
end Critical.TwoRow

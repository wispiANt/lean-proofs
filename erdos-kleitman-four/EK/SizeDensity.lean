module

public import EK.OperatorPartition

@[expose] public section


open Finset EMC
noncomputable section
namespace EK
variable {k : ℕ} {F : Family k}

/-- Proportion of the j-th layer present. For missing proportions use the
complement family. -/
def density (F : Family k) (j : ℕ) : ℝ :=
  ((F.filter (fun A => A.card = j)).card : ℝ) / (4*k+1).choose j

theorem density_avg (F : Family k) (j : ℕ) :
    density F j = avg (layer j univ) (ind F) := by
  have e : (layer j univ).filter (· ∈ F) = F.filter (fun A => A.card = j) := by
    ext
    simp [layer, and_comm]
  unfold avg ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, e]
  simp [layer, card_powersetCard, Point, density]

theorem density_nonneg (F : Family k) (j : ℕ) : 0 ≤ density F j := by
  unfold density
  positivity

theorem density_mono (hu : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 4*k+1) : density F i ≤ density F j := by
  have h : j ≤ (univ : Finset (Point k)).card := by simpa [Point]
  rw [density_avg, density_avg, ← avg_inc_marginal h hij]
  apply avg_mono
  intro X hx
  have hn : (layer i X).Nonempty :=
    powersetCard_nonempty.mpr (hij.trans (mem_powersetCard.mp hx).2.ge)
  refine le_trans ?_ (avg_const hn (ind F X)).le
  apply avg_mono
  intro Y hy
  have imp := fun hY => hu Y hY X (mem_powersetCard.mp hy).1
  unfold ind
  split_ifs <;> first | norm_num; done | tauto

theorem density_low (hk : 3 ≤ k) (hf : NoFour F) :
    density F (k-2) ≤ 3 * density (univ \ F) (k+1) := by
  rw [density_avg, density_avg,
      ← avg_disj_marginal univ (k-2) (k+1) (by simp [Point]; omega),
      ← avg_mul_left]
  apply avg_mono
  intro X hx
  by_cases hxf : X ∈ F
  · rw [ind, ite_eq_left hxf]
    linarith [Operator.missing_third hk hf hx hxf]
  · rw [ind, ite_eq_right hxf, ← Operator.ind_dot]
    exact mul_nonneg (by norm_num) (Spec.nonneg _ _)

end EK

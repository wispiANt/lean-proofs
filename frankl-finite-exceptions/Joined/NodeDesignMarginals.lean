module

public import Joined.DesignationRootMean
public import Joined.NodeDesignLaw

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_marginals {m N : ℕ} (A M : Row m) (D T : Row N)
    (hM : M ⊆ A) (hT : T ⊆ D) (w : Fin m → ℝ) (v : Fin N → ℝ)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) :
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let mass := nodeDesignMass F G
    DesignationLaw univ mass (fun x => x.1 • A) univ M.card (A.card-M.card) w ∧
    DesignationLaw univ mass (fun x => x.2 • D) univ T.card (D.card-T.card) v := by
  intro F G mass
  have hF : ∀ π, 0 < F π := fun _ => prod_pos fun _ _ => hw _
  have hG : ∀ ρ, 0 < G ρ := fun _ => prod_pos fun _ _ => hv _
  have hf : 0 < 𝔼 π, F π := by
    rw [expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun x _ => hF x) univ_nonempty)
      (by rw [card_univ];positivity)
  have hg : 0 < 𝔼 ρ, G ρ := by
    rw [expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun x _ => hG x) univ_nonempty)
      (by rw [card_univ];positivity)
  have h := (node_design_mass F G hF hG).2.2
  constructor
  · intro f
    unfold mass
    rw [h,← node_design_law A M hM w f]
    simp only [mul_right_comm (F _) (G _),← mul_expect,← expect_mul]
    exact mul_div_mul_right _ _ hg.ne'
  · intro f
    unfold mass
    rw [h,← node_design_law D T hT v f]
    simp only [mul_assoc,← mul_expect,← expect_mul]
    exact mul_div_mul_left _ _ hf.ne'

end Window.Pairs

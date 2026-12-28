module

public import Joined.NodeFreeTilt

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeDesignMass {α β : Type*} [Fintype α] [Fintype β]
    (F : α → ℝ) (G : β → ℝ) (x : α × β) :=
  F x.1*G x.2/((∑ a, F a)*(∑ b, G b))

theorem node_design_mass {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (F : α → ℝ) (G : β → ℝ) (hF : ∀ x, 0 < F x) (hG : ∀ y, 0 < G y) :
    (∀ x, 0 ≤ nodeDesignMass F G x) ∧ (∑ x, nodeDesignMass F G x) = 1 ∧
    ∀ f : α × β → ℝ, (∑ x, nodeDesignMass F G x * f x) =
      (𝔼 x, 𝔼 y, F x*G y*f (x,y))/((𝔼 x, F x)*(𝔼 y, G y)) := by
  have hf : 0 < ∑ a, F a := sum_pos (fun a _ => hF a) univ_nonempty
  have hg : 0 < ∑ b, G b := sum_pos (fun a _ => hG a) univ_nonempty
  unfold nodeDesignMass
  refine ⟨fun x => div_nonneg (mul_pos (hF _) (hG _)).le (mul_pos hf hg).le,?_,?_⟩
  · rw [← sum_div,Fintype.sum_prod_type]
    simp_rw [← mul_sum,← sum_mul]
    exact div_self (mul_pos hf hg).ne'
  intro f
  simp only [div_mul_eq_mul_div,← sum_div,Fintype.sum_prod_type,expect_eq_sum_div_card,card_univ]
  have ha : (0:ℝ) < Fintype.card α := by positivity
  have hb : (0:ℝ) < Fintype.card β := by positivity
  field_simp

end Window.Pairs

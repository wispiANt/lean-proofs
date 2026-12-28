module

public import Joined.NodeFullDesign
public import Joined.NodeMarkedDesign

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeWeights {n : ℕ} (r g a : ℕ) (S β : ℝ) (w c : Fin n → ℝ) : Prop :=
  ((∀ x, β ≤ w x) ∧ ∀ x, |w x-1| ≤ (↑(2:ℕ):ℝ)*|c x|) ∨
  (a ≤ r ∧ ∃ u : Fin n → ℝ, (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ |c x|) ∧
    w = fun x => 1+1/S^2*(g:ℝ)*u x)

theorem node_design_choice (C β : ℝ) (hc : 0 ≤ C) (hβ : 0 < β) (hb : β ≤ 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {n r g M a b : ℕ}
    (_ : 0 < r) (_ : 96 ≤ g) (_ : 20*M ≤ g) (_ : 19*(r*g) ≤ 20*n)
    (α S : ℝ), 0 ≤ α → 1 ≤ S → α ≤ 1/36 → ((a:ℝ)+b)+r ≤ α*(r*g) →
    ∀ (w c : Fin n → ℝ), NodeWeights r g a S β w c →
    (∀ x, |c x| ≤ C) → (∑ x, c x = 0) → (∑ x, c x^2) ≤ r*S^2 →
    (∀ x, 0 < w x) ∧ DesignationData univ a b w c β C 12 r S α ∧
      ∃ X, 0 ≤ X ∧ X ≤ R*((α*S)^2+(1/S)^2) ∧ NodeCyclicTilt r g M a w X := by
  let B := 2*(8*(6/36)/β)*(4*C)
  let F := 12*(1+Real.exp B+B)*(16/β)^2
  let G := 64*12*(1+Real.exp (128*C)+128*C)*16^2
  have hf : 0 ≤ F := by unfold F B;positivity
  have hg' : 0 ≤ G := by unfold G;positivity
  refine ⟨F*12^2+G,by positivity,?_⟩
  intro n r g M a b hr hg hM hn α S ha hs hmin hsize w c hw hcoef hzero hss
  rcases hw with ⟨h₁,h₂⟩|⟨hm,u,hu,hdev,rfl⟩
  · simp only [Nat.cast_ofNat] at h₂
    obtain ⟨h,X,hx,ht,hcy⟩ := node_full_design hr (by omega) hM hn α S C β ha
      (by linarith) hc hβ hmin hsize w c h₁ h₂ hcoef hzero hss
    refine ⟨fun x => hβ.trans_le (h₁ x),h,X,hx,ht.trans ?_,hcy⟩
    change F*(12*(α*S))^2 ≤ _
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right hg') (le_add_of_nonneg_right (sq_nonneg _))
      (sq_nonneg _) (by positivity)
  · obtain ⟨h,X,hx,ht,hcy⟩ := node_marked_design hr hg hm hM hn α S C β ha hs hc hb
      hmin hsize u c hu hdev hcoef hzero hss
    refine ⟨fun x => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (hu x)),
      h,X,hx,ht.trans ?_,hcy⟩
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (sq_nonneg _))
      (sq_nonneg _) (by positivity)

end Window.Pairs

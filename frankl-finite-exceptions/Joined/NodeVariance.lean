module

public import Joined.NodeCentered

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeVariance {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (c : Fin n → ℝ) (r P : ℝ) : ℝ≥0 :=
  ((1-1/r)*((∑ x, nodeCentered σ c x^2)+(∑ y, nodeCentered τ c y^2))/(r*P^2)).toNNReal

theorem node_variance {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : univ.map τ ⊆ Iᶜ)
    (c : Fin n → ℝ) (hc : ∑ x ∈ I, c x = 0) (hd : ∑ x ∈ Iᶜ, c x = 0)
    (r P S C d : ℝ) (hr : 1 ≤ r) (hp : 0 < P) (hC : 0 ≤ C) (hd₀ : 0 ≤ d)
    (hb : ∀ x, |c x| ≤ C) (hs : (∑ x, c x^2) ≤ r*S^2) (hsmall : 32*d*S^2 ≤ P^2) :
    let a := nodeCentered σ c
    let b := nodeCentered τ c
    let v := nodeVariance σ τ c r P
    let V := (∑ x, a x^2) + ∑ y, b y^2
    (∑ x, a x) = 0 ∧ (∑ y, b y) = 0 ∧ (∀ x, |a x| ≤ 2*C) ∧
      (∀ y, |b y| ≤ 2*C) ∧ V ≤ r*S^2 ∧ (v:ℝ) = (1-1/r)*V/(r*P^2) ∧ d*(v:ℝ) ≤ 1/32 := by
  intro a b v V
  obtain ⟨ha,h₁,hs₁,_⟩ := node_centered σ c I hin hc C hC hb
  obtain ⟨hb',h₂,hs₂,_⟩ := node_centered τ c Iᶜ hout hd C hC hb
  have h := add_le_add hs₁ hs₂
  rw [sum_add_sum_compl] at h
  have hv : V ≤ r*S^2 := h.trans hs
  have h₀ : 0 ≤ 1-1/r := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr |>.trans (by norm_num))
  have hv₀ : 0 ≤ V := by unfold V; positivity
  have he : (v:ℝ) = (1-1/r)*V/(r*P^2) := Real.coe_toNNReal _ (by
    change 0 ≤ (1-1/r)*V/(r*P^2)
    positivity)
  refine ⟨ha,hb',h₁,h₂,hv,he,?_⟩
  rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h' := (mul_le_of_le_one_left hv₀ (show 1-1/r ≤ 1 by exact sub_le_self _ (by positivity))).trans hv
  linarith [mul_le_mul_of_nonneg_left h' hd₀,mul_le_mul_of_nonneg_left hsmall (show 0 ≤ r by linarith)]

end Window.Pairs

module

public import Joined.NodeCyclicMono
public import Joined.NodeDesignChoice

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_part_choice (C β : ℝ) (hc : 0 ≤ C) (hβ : 0 < β) (hb : β ≤ 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {n m r g M a b : ℕ}
    (_ : 0 < r) (_ : 96 ≤ g) (_ : 20*M ≤ g) (_ : 19*(r*g) ≤ 20*m)
    (α S : ℝ), 0 ≤ α → 1 ≤ S → α ≤ 1/36 → (b:ℝ)+r ≤ α*(r*g) → a ≤ b →
    ∀ (w : Fin m → ℝ) (c : Fin n → ℝ) (φ : Fin m ↪ Fin n) (I : Row n),
    univ.map φ = I → NodeWeights r g a S β w (fun x => c (φ x)) →
    (∀ x, |c x| ≤ C) → (∑ x ∈ I, c x = 0) → (∑ x, c x^2) ≤ r*S^2 →
    ∀ X, R*((α*S)^2+(1/S)^2) ≤ X →
    (∀ x, 0 < w x) ∧ DesignationData univ a (b-a) w (fun x => c (φ x)) β C 12 r S α ∧
      NodeCyclicTilt r g M a w X := by
  obtain ⟨R,hR,h⟩ := node_design_choice C β hc hβ hb
  refine ⟨R,hR,?_⟩
  intro n m r g M a b hr hg hm hn α S hα hs hα' hsize hab w c φ I he hw hbd hz hss X hx
  have he' : (a:ℝ)+(↑(b-a:ℕ):ℝ) = b := by rw [Nat.cast_sub hab];ring
  have hh := hss
  have hsq := (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun x _ _ => sq_nonneg (c x))).trans hh
  rw [← he,sum_map] at hsq hz
  obtain ⟨h₁,h₂,Y,_,hy,h₃⟩ := h hr hg hm hn α S hα hs hα' (by rw [he'];exact hsize)
    w (fun x => c (φ x)) hw (fun _ => hbd _) hz hsq
  exact ⟨h₁,h₂,node_cyclic_mono h₃ (hy.trans hx)⟩

end Window.Pairs

module

public import Joined.NodeMarkedTilt

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeCyclicTilt {n : ℕ} (r g M marks : ℕ) (w : Fin n → ℝ) (ν : ℝ) : Prop :=
  ∀ (b rows j i : ℕ) (I : Finset ℕ), 0 < b → 5*b ≤ 3*r → r ≤ 3*rows →
    I.card = b → j+i = marks → i ≤ (receivedSlots 0 marks rows I).card →
    ∀ k, b*(g-M) ≤ k → k ≤ b*(g+M) → NodeTiltBound k j i w (b*ν)

theorem node_cyclic_marked {n r g M marks : ℕ}
    (hr : 0 < r) (hg : 96 ≤ g) (hm : marks ≤ r) (hM : 20*M ≤ g) (hn : 19*(r*g) ≤ 20*n)
    (a : Fin n → ℝ) (ha : ∀ x, 0 ≤ a x) (σ B : ℝ) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hosc : ∀ x y, 128*σ*|a x-a y| ≤ B) :
    NodeCyclicTilt r g M marks (fun x => 1+σ*(g:ℝ)*a x)
      (64*12*(1+Real.exp B+B)*16^2*(σ^2*(∑ x,(a x)^2)/(r:ℝ))) := by
  intro b rows j i I hb hbr hrows hi hj hz k hk hl
  subst marks
  have hu := node_marked_tilt I hi (card_pos.mp (hi.symm ▸ hb)) hrows hz hm hr hg hbr hM hn
    hk hl a ha σ B hσ hB hosc
  dsimp only at hu
  convert hu using 1 <;> ring

end Window.Pairs

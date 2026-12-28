module

public import Joined.NodeCyclicFull

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cyclic_mono {n r g M marks : ℕ} {w : Fin n → ℝ} {X Y : ℝ}
    (h : NodeCyclicTilt r g M marks w X) (hxy : X ≤ Y) :
    NodeCyclicTilt r g M marks w Y := by
  intro b rows j i I hb hbr hrows hi hj hz k hk hl
  obtain ⟨a,d,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩ :=
    h b rows j i I hb hbr hrows hi hj hz k hk hl
  exact ⟨a,d,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,
    h₁₄.trans (mul_le_mul_of_nonneg_left hxy (by positivity))⟩

end Window.Pairs

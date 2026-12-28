module

public import Joined.NodeShift

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeSafeRows {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K : ℕ)
    (h₀ ε P : ℝ) (D : Family n) : Family n := by
  classical
  exact D.filter fun X => -ε*P/(↑(2:ℕ):ℝ) ≤ nodeResidual I c K 1 h₀ X

theorem node_safe_shifted {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K : ℕ)
    (h₀ ε P : ℝ) (D : Family n) (hc : NodeScore I c) (hD : Shifted D) :
    Shifted (nodeSafeRows I c K h₀ ε P D) := by
  intro X x y h hx hy hxy
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hD X x y h₁ hx hy hxy,
    h₂.trans (node_shift I c K 1 h₀ hc X x y hx hy hxy).2.2⟩

end Window.Pairs

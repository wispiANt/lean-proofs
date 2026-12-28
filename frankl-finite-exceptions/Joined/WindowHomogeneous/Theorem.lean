module

public import Joined.WindowHomogeneous.Conclusion
public import Joined.WindowHomogeneous.TreeAdverse
public import Joined.WindowPair.Final

@[expose] public section

/-! Theorem H from the gain of the pairs of single rows. -/

open Window.Location
namespace WindowHomogeneous


theorem H_of_pair_nodes (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 → ∃ c : ℝ, 0 < c ∧
    PairNodes ε c WindowPair.leafGain) : Stmt_H := by
  refine H_of_section_inputs fun ε hε hε₁ => ?_
  obtain ⟨c,hc,hp⟩ := h ε hε hε₁
  obtain ⟨C,δ₀,h₁,h₂,h₃,h₄⟩ := WindowPair.pair_gain
  exact section_inputs hε hc WindowPair.leafGain_nonneg (fun _ _ _ _ _ => rfl) hp
    ⟨C,δ₀,h₁,h₂,h₃,fun δ hδ hδ' q hq s hs => h₄ δ hδ hδ' q hq s ε hs⟩

end WindowHomogeneous

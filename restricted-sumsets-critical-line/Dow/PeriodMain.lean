module

public import Dow.PeriodBound
public import Dow.SmallSpan

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime]

theorem near_H (H V : Finset (ZMod p)) (hv : 2 ≤ #V)
    (hlo : 10^25*#V ≤ #H) (hhi : 10^25*#V + #H ≤ p)
    (h : ∀ i ∈ V, ∀ j ∈ V, 1000 * loss H (i-j) ≤ 1002 * (#V-1)) :
    ∃ (x t : ZMod p) (l : ℕ), t ≠ 0 ∧ l ≤ p ∧
      #(H \ arc x t l) + #(arc x t l \ H) ≤ 2000 * #V := by
  obtain ⟨t,L,ht,hL,hL',hend,hs⟩ := near_scale H V hv hlo hhi h
  obtain ⟨x,l,hl,he⟩ := near_smooth H t _ _ ht hv hlo hhi hL hL' hend hs
  exact ⟨x,t,l,ht,hl,he⟩

theorem near_V (H V : Finset (ZMod p)) (hv : 2 ≤ #V)
    (hlo : 10^25*#V ≤ #H) (hhi : 10^25*#V + #H ≤ p)
    (h : ∀ i ∈ V, ∀ j ∈ V, 1000 * loss H (i-j) ≤ 1002 * (#V-1)) :
    ∃ t : ZMod p, t ≠ 0 ∧ ∃ b ∈ V, ∃ D : ℕ, 1000 * D ≤ 1003 * (#V-1) ∧
      b+D • t ∈ V ∧ V ⊆ arc b t (D+1) := by
  obtain ⟨t,L,ht,hL,hL',hend,hs⟩ := near_scale H V hv hlo hhi h
  exact ⟨t,ht,near_span ht hv hlo hhi h hL hL' hend hs⟩

end Dow

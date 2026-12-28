module

public import Joined.Layout.NodeLayoutBuild
public import Joined.Layout.NodeLayoutIdentities

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_layout (r q : ℕ) (hq : 20 ≤ q) (he : q%2 = 0) (hr : q ≤ r/q) :
    let root : RowVertex := (range r,r/q)
    ∃ U V L R, NodeLayout q (r%2) root U V L R ∧ root ∈ U ∧
      (∀ i ∈ U.erase root, 5*i.1.card ≤ 3*r) ∧
      q ≤ (L root).1.card ∧ q ≤ (R root).1.card ∧
      5*(L root).1.card ≤ 3*r ∧ 5*(R root).1.card ≤ 3*r ∧
      (∀ f : ℕ → ℝ, (∑ j ∈ V, ∑ x ∈ j.1, f x) = ∑ x ∈ range r, f x) := by
  intro root
  obtain ⟨U,V,L,R,h,hi,hb⟩ := node_layout_build (node_assembly_exists r q hq he hr) (range r) (card_range r)
  have hu : root ∈ U := hi (by have := Nat.div_le_self r q;omega)
  have hg : 20 ≤ root.2 := hq.trans hr
  obtain ⟨hd,hs,hf⟩ := h.2.2.2.2.2.1 root hu
  obtain ⟨ha,hb',hc,he'⟩ := hf.2.2.2.2.2.2.2.2.2 hg
  have ht : (L root).1.card+(R root).1.card = r := by
    rw [← card_union_of_disjoint hd,hs];exact card_range r
  rw [ht] at hc he'
  exact ⟨U,V,L,R,h,hu,fun i h' => hb i (mem_erase.mp h').2 (mem_erase.mp h').1 hg,
    ha,hb',hc,he',(node_layout_identities h hu).2.2⟩

end Window.Pairs

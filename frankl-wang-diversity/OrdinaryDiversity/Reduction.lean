module

public import OrdinaryDiversity.Small
public import OrdinaryDiversity.Layers

@[expose] public section

open Finset
namespace FranklWang
variable {n k : ℕ} {F : Family n}

/-- The remaining combinatorial assertion needed at each fixed n. Only
the single starting rank floor(n/4) is required. Any later shadow through
the upper middle rank can supply the triple. -/
def middleAssertion (n : ℕ) : Prop :=
  ∀ G : Family n, uniform G (n/4) → intersecting G → large G (n/4) →
    ∃ t T, n/4 ≤ t ∧ t ≤ (n+1)/2 ∧ #T = 3 ∧ upper (up G t) T

theorem reduce_to_middle (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hu : uniform F k) (hf : intersecting F)
    (middle : 16 ≤ n → middleAssertion n) : conclusion F k := by
  by_cases small : k ≤ 3
  · exact franklWang_small hk hn hu hf small
  apply of_large_upper hk hn hu
  intro hl
  have hs : k ≤ n/4 := by omega
  have init := large_up hu hk hs (by omega) hl (by omega)
  obtain ⟨t,T,ht,ht',hc,h⟩ :=
    middle (by omega) (up F (n/4)) up_uniform (up_intersecting hf) init
  have g := descend up_uniform hc ht (by omega) h
  exact ⟨T,hc,descend hu hc hs (by omega) g⟩

theorem small_ground (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hu : uniform F k) (hf : intersecting F) (hsmall : n < 16) : conclusion F k :=
  reduce_to_middle hk hn hu hf (by omega)

end FranklWang

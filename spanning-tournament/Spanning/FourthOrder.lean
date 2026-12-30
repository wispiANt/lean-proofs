module

public import Spanning.MarkedRecursion
public import Spanning.Eight
public import Spanning.Seven

@[expose] public section
namespace Spanning
variable {n k : Nat} {D : Digraph n}

/-- At order twenty a vertex with at most six forced incidences
has a partner with no conflict, since 3 · 6 < 19. -/
private theorem mark_twenty (hn : n = 20) (d : Semicomplete D) (h : Strong D 15)
    (x : Fin n) (cap : loadAt D x ≤ 6) : MarkedSolution D 8 x := by
  apply marked_recursion (by decide) (by omega) (by omega) d h x 1 (by decide)
    (by rw [show n-2*8-1 = 3 by omega]; omega)
  · intro m H eq hd hs
    exact bangJensenJordan_seven (by omega) hd hs
  · intro absurd
    contradiction

/-- At excess four any specified endpoint has a partner with at most one
conflict. The only possible mark passed to order twenty loses two forced
incidences, hence the special base is sufficient. -/
theorem fourth_marked (hk : 9 ≤ k) (hn : n = 2*k+4) (d : Semicomplete D)
    (h : Strong D (2*k-1)) (x : Fin n) : MarkedSolution D k x := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have cap := load_bound (by omega) d h x
    apply marked_recursion (by omega) (by omega) (by omega) d h x 2 (by decide)
    · rw [show n-2*(k+1)-1 = 3 by omega]
      omega
    · intro m H eq hd hs
      by_cases eight : k = 8
      · subst k
        exact bangJensenJordan_eight (by omega) hd hs
      obtain ⟨T,t,s,str,_⟩ := ih (by omega) (by omega) hd hs ⟨0,by omega⟩
      exact ⟨T,t,s,str⟩
    · intro _ m H eq hd hs i low
      by_cases eight : k = 8
      · subst k
        exact mark_twenty (by omega) hd hs i (by omega)
      exact ih (by omega) (by omega) hd hs i

theorem fourth_order (hk : 9 ≤ k) (hn : n = 2*k+4) (d : Semicomplete D)
    (h : Strong D (2*k-1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  obtain ⟨T,t,s,str,_⟩ := fourth_marked hk hn d h ⟨0,by omega⟩
  exact ⟨T,t,s,str⟩

end Spanning

module

public import Spanning.FourthOrder
public import Spanning.MarkedMiddle
public import Spanning.NineStrong

@[expose] public section
namespace Spanning
variable {n k : Nat} {D : Digraph n}

/-- A prescribed mark can be passed down until the excess is half
the connectivity parameter. At most one conflict occurs at every step. -/
theorem marked_short (range : (10 ≤ k ∧ n = 2*k+5) ∨ (12 ≤ k ∧ n = 2*k+6))
    (d : Semicomplete D) (h : Strong D (2*k-1)) (x : Fin n) : MarkedSolution D k x := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases mid : 5*(k+1) ≤ 2*n
    · exact marked_middle (by omega) mid (by omega) d h x
    have cap := load_bound (by omega) d h x
    apply marked_recursion (by omega) (by omega) (by omega) d h x 2 (by decide)
    · rcases range with ⟨_,e⟩|⟨_,e⟩
      · rw [show n-2*(k+1)-1 = 4 by omega]
        omega
      rw [show n-2*(k+1)-1 = 5 by omega]
      omega
    · intro m H eq hd hs
      obtain ⟨T,t,s,str,_⟩ := ih (by omega) hd hs ⟨0,by omega⟩
      exact ⟨T,t,s,str⟩
    · intro _ m H eq hd hs i _
      exact ih (by omega) hd hs i

theorem six_orders (hk : 9 ≤ k) (hn : 2*k+1 ≤ n) (hi : n ≤ 2*k+6)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases short : n ≤ 2*k+3
  · exact three_orders (by omega) hn short d h
  by_cases four : n = 2*k+4
  · exact fourth_order hk four d h
  by_cases mid : 5*k ≤ 2*n
  · exact bangJensenJordan_middle (by omega) mid (by omega) d h
  obtain ⟨T,t,s,str,_⟩ := marked_short (k := k) (by omega) d h ⟨0,by omega⟩
  exact ⟨T,t,s,str⟩

end Spanning

module

public import Spanning.SafeFlip
public import Spanning.SelectEdge
public import Spanning.Priority

@[expose] public section
namespace Spanning
variable {n k a : Nat} {T D : Digraph n} {X Y : List (Fin n)}

private theorem source_improvement (t : Tournament T) (sub : Subgraph T D)
    (h : Strong D (2*k-1)) (b : Bad k T X Y) (f : Floor k X.length T)
    (big : k+2 ≤ 2*X.length) (order : 5*k ≤ 2*n) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k T P Q := by
  obtain ⟨x,hx,y,hy,e,p,q,extra⟩ := select_edge t h b f big order
  obtain ⟨tv,vs,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  exact ⟨_,tv,vs,fun c => tv.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => safe_flip t b f hx hy p q extra⟩

/-- Once all small sides have been eliminated, sweep the remaining sizes
in increasing order. Degree optimality is no longer required. -/
theorem finish_floor (h : Strong D (2*k-1)) (order : 5*k ≤ 2*n) (kn : k < n)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor k a T) (big : k+2 ≤ 2*a) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V k := by
  have step (j : Nat) : ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Floor k (a+j) V := by
    induction j with
    | zero => exact ⟨T,t,sub,f⟩
    | succ j ih =>
      obtain ⟨W,tw,sw,fw⟩ := ih
      apply raise_floor tw sw fw
      intro U X Y tu su fu b eq
      by_cases xy : X.length ≤ Y.length
      · rw [Nat.min_eq_left xy] at eq
        rw [← eq] at fu ⊢
        exact source_improvement tu su h b fu (by omega) order
      rw [Nat.min_eq_right (by omega)] at eq
      rw [← eq] at fu ⊢
      obtain ⟨V,tv,sv,gone,safe⟩ := source_improvement (rev_tournament tu)
        (rev_subgraph su) (rev_strong h) b.dual fu.dual (by omega) order
      refine ⟨rev V,rev_tournament tv,rev_subgraph sv,fun c => gone c.dual,?_⟩
      intro P Q c bound
      exact (safe Q P c.dual (by rwa [Nat.min_comm])).dual
  obtain ⟨V,tv,sv,fv⟩ := step (n+1)
  refine ⟨V,tv,sv,strong_of_floor tv kn ?_⟩
  intro P Q b
  obtain ⟨l,r⟩ := fv P Q b
  omega

end Spanning

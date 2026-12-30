module

public import Spanning.Secondary
public import Spanning.Separation

@[expose] public section
namespace Spanning

/-- If at least 2k−1 vertices survive, orient the cut so the sink side
has at least k vertices. Induct on the number of deletions. -/
theorem strong_of_exclusion {n k : Nat} {D T : Digraph n}
    (hn : 3*k ≤ n+2) (order : k < n) (h : Strong D (2*k-1)) (opt : OptimalAt k T D)
    (deg : ∀ v, k ≤ indeg T v ∧ k ≤ indeg (rev T) v)
    (exclude : ∀ {U H : Digraph n} {s : List (Fin n)} {X : Fin n → Prop},
      Strong H (2*k-1) → OptimalAt k U H → (∀ v, k ≤ indeg U v) →
      s.Nodup → s.length < k →
      (∀ r : List (Fin n), r.Nodup → r.length < s.length → Crosses U r) →
      Sep U s X → (∃ v, v ∉ s ∧ X v) →
      (∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) → False) :
    Strong T k := by
  have t := opt.1.1
  refine strong_iff_cuts.mpr ⟨order,?_⟩
  intro s
  generalize eq : s.length = j
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    intro nd hs
    have minimal (r : List (Fin n)) (nr : r.Nodup) (lt : r.length < s.length) : Crosses T r :=
      ih _ (by omega) r rfl nr (by omega)
    have sz : s.length < k := by omega
    intro A y x hy hx ay nx
    apply Classical.byContradiction
    intro fail
    have cut : Sep T s (fun v => ¬ A v) := by
      intro u v hu hv nu nv
      have av := Classical.byContradiction nv
      have ne : u ≠ v := fun e => nu (e.symm ▸ av)
      exact (t.1.2 u v ne).resolve_right fun e => fail ⟨v,u,hv,hu,av,nu,e⟩
    by_cases large : ∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ A v ∧ v ∉ L
    · apply exclude h opt (fun v => (deg v).1) nd sz minimal cut ⟨x,hx,nx⟩
      intro L ll
      obtain ⟨v,hv,av,out⟩ := large L ll
      exact ⟨v,hv,fun f => f av,out⟩
    · have dual : Sep (rev T) s A := fun u v hu hv au nv =>
        cut v u hv hu nv (fun f => f au)
      have smaller (r : List (Fin n)) (nr : r.Nodup) (lt : r.length < s.length) :
          Crosses (rev T) r := by
        apply crosses_iff.mpr
        exact fun i j hi hj => rev_reach (crosses_iff.mp (minimal r nr lt) j i hj hi)
      apply exclude (rev_strong h) (rev_optimal opt) (fun v => (deg v).2)
        nd sz smaller dual ⟨y,hy,ay⟩
      intro L ll
      apply Classical.byContradiction
      intro small
      apply large
      intro R lr
      apply Classical.byContradiction
      intro cover
      have sub : List.finRange n ⊆ s ++ L ++ R := by
        intro v _
        simp only [List.mem_append]
        by_cases vs : v ∈ s
        · exact .inl (.inl vs)
        by_cases av : A v
        · exact .inr (Classical.byContradiction fun f => cover ⟨v,vs,av,f⟩)
        · exact .inl (.inr (Classical.byContradiction fun f => small ⟨v,vs,av,f⟩))
      have count := (List.nodup_finRange n).length_le_of_subset sub
      simp only [List.length_finRange,List.length_append] at count
      omega

end Spanning

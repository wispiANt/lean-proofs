module

public import Spanning.SevenSide

@[expose] public section
namespace Spanning.SevenSide
open Classical
variable {n k : Nat} {T : Digraph n} {X Y : List (Fin n)}

/-- Even three distinct mates are impossible. In the tournament on X
and these three vertices, the seven vertices of X have at most five wins
each, and the three mates have at most three each. -/
theorem unique_excluded (t : Tournament T) (hn : k < n) (f : Floor k 7 T)
    (b : Bad k T X Y) (eq : X.length = 7)
    (x) (hx : x ∈ X) (ex : Excluded k T X Y x) (y) (_hy : y ∈ X)
    (ey : Excluded k T X Y y) : x = y := by
  obtain ⟨a,b',ab,ma,mb⟩ := ex
  obtain ⟨c,_,_,mc,_⟩ := ey
  apply Classical.byContradiction
  intro ne
  have diff (i) (m : Mate k T X Y x i) : i ≠ c :=
    fun e => t.2 c x (e ▸ m.2.2.1) (mc.2.2.2.1 x hx ne)
  let H := [a,b',c]
  have nh : H.Nodup := by simp [H,ab,diff a ma,diff b' mb]
  have mate (i) (hi : i ∈ H) : ∃ v, Mate k T X Y v i := by
    simp [H] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨x,ma⟩
    · exact ⟨x,mb⟩
    exact ⟨y,mc⟩
  have nd : (X ++ H).Nodup := by
    refine List.nodup_append.mpr ⟨b.nx,nh,?_⟩
    intro i ix j jh e
    obtain ⟨_,m⟩ := mate j jh
    exact m.1 (e ▸ ix)
  have dis (i) (hi : i ∈ X ++ H) : i ∉ Y := by
    rcases List.mem_append.mp hi with ix|ih
    · exact b.disjoint t i ix
    obtain ⟨_,m⟩ := mate i ih
    exact m.2.1
  have xc (i) (ix : i ∈ X) : entries (rev T) (X ++ H) i ≤ 5 := by
    have := six_wins_bound t nd b.ny dis i (b.cross i ix)
    have := degree t hn f i
    have := b.size
    omega
  have hc (i) (ih : i ∈ H) : entries (rev T) (X ++ H) i ≤ 3 := by
    obtain ⟨v,m⟩ := mate i ih
    have incl : ((X ++ H).filter fun j => decide (rev T j i)) ⊆ v :: H.erase i := by
      intro j hj
      obtain ⟨jmem,arc⟩ := List.mem_filter.mp hj
      have ij : T i j := of_decide_eq_true arc
      apply List.mem_cons.mpr
      rcases List.mem_append.mp jmem with jx|jh
      · exact .inl (Classical.byContradiction fun e => t.2 i j ij (m.2.2.2.1 j jx e))
      exact .inr (nh.mem_erase_iff.mpr ⟨fun e => t.1.1 i (e ▸ ij),jh⟩)
    have le := List.Nodup.length_le_of_subset (nd.filter _) incl
    rw [List.length_cons,List.length_erase_of_mem ih] at le
    exact le
  have sx := (SixSide.sum_cap _ _ _ xc).1
  have sh := (SixSide.sum_cap _ _ _ hc).1
  have cnt := internal_count (rev_tournament t) nd
  rw [List.map_append,List.sum_append,List.length_append] at cnt
  have len : H.length = 3 := rfl
  rw [eq,len] at cnt
  omega

end Spanning.SevenSide

module

public import Spanning.Counting
public import Spanning.Low
public import Spanning.Dual

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n}

theorem minimum_indeg (hk : 1 ≤ k) (hn : 2*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (x : Fin n) :
    k ≤ indeg T x := by
  apply Nat.le_of_not_lt
  intro low
  obtain ⟨R,nd,keep,lt⟩ := low_set m low
  exact Nat.not_le_of_lt lt (retained_average hk hn d h m.1 nd keep)

/-- Every squared-indegree minimizer has both semidegrees at least k. -/
theorem minimum_semidegree (hk : 1 ≤ k) (hn : 2*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (x : Fin n) :
    k ≤ indeg T x ∧ k ≤ indeg (rev T) x :=
  ⟨minimum_indeg hk hn d h m x,
   minimum_indeg (D := rev D) hk hn ⟨d.1,fun a b ne => (d.2 a b ne).symm⟩
     (rev_strong h) (rev_minimum m) x⟩

theorem exists_semidegree (hk : 1 ≤ k) (hn : 2*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T, Minimum T D ∧ ∀ x, k ≤ indeg T x ∧ k ≤ indeg (rev T) x := by
  obtain ⟨T,m⟩ := exists_minimum d
  exact ⟨T,m,minimum_semidegree hk hn d h m⟩

theorem minimum_regular (hk : 1 ≤ k) (hn : 2*k+1 = n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (x : Fin n) :
    indeg T x = k ∧ indeg (rev T) x = k := by
  have := minimum_semidegree hk (by omega) d h m x
  have := indeg_add_rev m.1 x
  omega

end Spanning

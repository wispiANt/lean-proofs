module

public import Spanning.UniformMove
public import Spanning.SmallSweep

@[expose] public section
namespace Spanning
variable {n k a : Nat} {T D : Digraph n}

/-- Sweep both orientations while retaining a minimum of the degree potential. -/
theorem raise_minimum (d : Semicomplete D) (h : Strong D (2*k-1))
    (m : Minimum T D) (f : Floor k a T)
    (move : ∀ {H U : Digraph n} {X Y : List (Fin n)}, Semicomplete H → Strong H (2*k-1) →
      Minimum U H → Bad k U X Y → Floor k X.length U → X.length = a →
      ∃ V : Digraph n, Minimum V H ∧ ¬ Bad k V X Y ∧
        ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k U P Q) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k (a+1) V := by
  suffices ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Minimum V D ∧ Floor k (a+1) V by
    obtain ⟨V,_,_,mv,fv⟩ := this
    exact ⟨V,mv,fv⟩
  apply raise_floor_with (G := fun U => Minimum U D) m m.1 m.2.1 f
  intro U P Q _ _ mu fu b eq
  by_cases pq : P.length ≤ Q.length
  · rw [Nat.min_eq_left pq] at eq
    rw [← eq] at fu ⊢
    obtain ⟨V,mv,gone,safe⟩ := move d h mu b fu eq
    exact ⟨V,mv.1,mv.2.1,mv,gone,safe⟩
  rw [Nat.min_eq_right (by omega)] at eq
  rw [← eq] at fu ⊢
  have dr : Semicomplete (rev D) := ⟨d.1,fun x y ne => (d.2 x y ne).symm⟩
  obtain ⟨V,mv,gone,safe⟩ := move dr (rev_strong h) (rev_minimum mu) b.dual fu.dual eq
  refine ⟨rev V,rev_tournament mv.1,rev_subgraph mv.2.1,rev_minimum mv,fun c => gone c.dual,?_⟩
  intro A B c bound
  exact (safe B A c.dual (by rwa [Nat.min_comm])).dual


theorem uniform_triangle (hk : 11 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (f : Floor k 3 T) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 4 V := by
  apply raise_minimum d h m f
  intro H U X Y d h m b f eq
  have deg := minimum_indeg (k := k) (by omega) (by omega) d h m
  obtain ⟨L,nl,sub,_,tri,low⟩ := seven_low m.1 deg b f (by omega) (by omega)
  have all : X ⊆ L := by
    intro x hx
    apply Classical.byContradiction
    intro fresh
    have inc : x :: L ⊆ X := List.cons_subset.mpr ⟨hx,sub⟩
    have le := (List.nodup_cons.mpr ⟨fresh,nl⟩).length_le_of_subset inc
    rw [List.length_cons] at le
    have := tri eq
    omega
  have uniform := fun z zx zy x hx => (low x (all hx)).2.2 z zx zy
  have same (x) (hx : x ∈ X) : indeg U x = k + (X.length-3)/2 := by
    rw [(low x (all hx)).1,eq]
    rfl
  exact uniform_repair hk hn d h m f b (.inl eq) uniform same
    (uniform_move hk hn d h m b (.inl eq) uniform same)

end Spanning

module

public import Spanning.EightSideReduce
public import Spanning.GeneralCentre
public import Spanning.EightSideCount

@[expose] public section
namespace Spanning
variable {n : Nat} {D T : Digraph n}

/-- Eliminate sides of size eight in both orientations, then use the
central two-edge repair for the resulting floor of nine. -/
theorem finish_eight (hn : 52 ≤ n) (d : Semicomplete D) (h : Strong D 33)
    (t : Tournament T) (sub : Subgraph T D) (f : Floor 17 8 T) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V 17 := by
  suffices ∃ U : Digraph n, Tournament U ∧ Subgraph U D ∧ Floor 17 9 U by
    obtain ⟨U,tu,su,fu⟩ := this
    exact finish_centre (k := 17) (by decide) hn h tu su fu
  have repair {D T : Digraph n} {X Y : List (Fin n)}
      (d : Semicomplete D) (h : Strong D 33) (t : Tournament T) (sub : Subgraph T D)
      (f : Floor 17 8 T) (b : Bad 17 T X Y) (eq : X.length = 8) :
      EightSide.Improves T D X Y :=
    Classical.byContradiction fun no =>
      EightSide.eight_impossible hn d h t b eq (EightSide.reduce hn t sub f b eq no)
  apply raise_floor t sub f
  intro U X Y tu su fu b eq
  by_cases xy : X.length ≤ Y.length
  · exact repair d h tu su fu b (by omega)
  have dr : Semicomplete (rev D) := ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩
  obtain ⟨V,tv,sv,gone,safe⟩ := repair dr (rev_strong h) (rev_tournament tu) (rev_subgraph su)
    fu.dual b.dual (by omega)
  refine ⟨rev V,rev_tournament tv,rev_subgraph sv,fun c => gone c.dual,?_⟩
  intro P Q c bound
  exact (safe Q P c.dual (by rwa [Nat.min_comm])).dual

end Spanning

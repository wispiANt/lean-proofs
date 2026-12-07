module

public import Diamond6
public import Diamond6.LinkTable

@[expose] public section

namespace Diamond6

/-- At maximum degree six, the edges have a 21-colouring in which any pair of
seeing edges have different colours. -/
theorem seeing_colouring (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.maxDegree ≤ 6) :
    ∃ c : G.edgeSet → Fin 21, DColouring G c :=
  colour_degree_six checkMasks (fun v => (G.degree_le_maxDegree v).trans h)

/-- At maximum degree six, there is a proper edge-colouring with 21 colours
in which every diamond (including a non-induced one) is rainbow. -/
theorem rainbow_diamond_degree_six.{u} (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.maxDegree ≤ 6) :
    ∃ c : G.edgeSet → Fin 21, Proper G c ∧ RainbowDiamonds G c := by
  obtain ⟨c,hc⟩ := seeing_colouring V G h
  exact ⟨c,(dColouring_iff c).mp hc⟩

#print axioms seeing_colouring
#print axioms rainbow_diamond_degree_six
#print axioms sees_iff_diamond_of_not_incident

end Diamond6

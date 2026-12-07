module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! The statement of Wang's rainbow-diamond conjecture at maximum degree six. -/

namespace Diamond6

open SimpleGraph

variable {V : Type*}

/-- At least three of the four cross adjacencies between `ab` and `cd`. -/
def Cross (G : SimpleGraph V) (a b c d : V) : Prop :=
  (G.Adj a c ∧ G.Adj b c) ∧ (G.Adj a d ∨ G.Adj b d) ∨
  (G.Adj a d ∧ G.Adj b d) ∧ (G.Adj a c ∨ G.Adj b c)

/-- The edges have a common endpoint. -/
def Incident (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  ∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (f : Sym2 V)

/-- Distinct edges see one another if they meet or have at least three cross edges. -/
def Sees (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ (Incident G e f ∨ ∃ a b c d,
    (e : Sym2 V) = s(a, b) ∧ (f : Sym2 V) = s(c, d) ∧ Cross G a b c d)

/-- A non-induced diamond: four distinct vertices with the five listed edges present.
The unused pair `cd` may also be adjacent in the host graph. -/
def IsDiamond (G : SimpleGraph V) (a b c d : V) : Prop :=
  G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ c ≠ d

/-- The five edges of the diamond whose omitted pair is `cd`. -/
def InDiamond (a b c d : V) (e : Sym2 V) : Prop :=
  e = s(a, b) ∨ e = s(a, c) ∨ e = s(a, d) ∨ e = s(b, c) ∨ e = s(b, d)

/-- Different incident edges have different colours. -/
def Proper (G : SimpleGraph V) (colour : G.edgeSet → Fin 21) : Prop :=
  ∀ e f, e ≠ f → Incident G e f → colour e ≠ colour f

/-- Every copy of `K₄` minus an edge is rainbow, even inside a `K₄`. -/
def RainbowDiamonds (G : SimpleGraph V) (colour : G.edgeSet → Fin 21) : Prop :=
  ∀ a b c d, IsDiamond G a b c d → ∀ e f : G.edgeSet,
    InDiamond a b c d e → InDiamond a b c d f → e ≠ f → colour e ≠ colour f

/-- The pairwise conflict-colouring formulation. -/
def DColouring (G : SimpleGraph V) (colour : G.edgeSet → Fin 21) : Prop :=
  ∀ e f, Sees G e f → colour e ≠ colour f

/-- The statement to be proved in `Solution.lean`. -/
def Statement (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree ≤ 6 → ∃ c : G.edgeSet → Fin 21, Proper G c ∧ RainbowDiamonds G c

/-- At maximum degree six, there is a proper edge-colouring with 21 colours
in which every diamond (including a non-induced one) is rainbow. -/
theorem rainbow_diamond_degree_six.{u} (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.maxDegree ≤ 6) :
    ∃ c : G.edgeSet → Fin 21, Proper G c ∧ RainbowDiamonds G c := by
  sorry

end Diamond6

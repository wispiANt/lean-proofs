module

public import Alspach.Defs

@[expose] public section

open SimpleGraph

namespace Alspach

universe v

/-- Statement of Bryant–Horsley–Pettersson (2014), Lemma 42. The paths use
`Walk.length` (the number of edges). The three shorter Hamilton cycles
have precisely the vertices other than `x` and `y`. -/
def StartDecomp42 : Prop :=
  ∀ (U : Type v) [Fintype U] [DecidableEq U] (k : ℕ) (x y : U),
    let u := Fintype.card U
    let K : SimpleGraph U := ⊤
    Even u → 16 ≤ u → 6 ≤ k → k ≤ u - 1 → x ≠ y →
      ∃ (I : Finset (Sym2 U)) (a b c d e : U)
        (H : K.Walk a a) (P : K.Walk x y) (C : K.Walk b b)
        (C₁ : K.Walk c c) (C₂ : K.Walk d d) (C₃ : K.Walk e e)
        (Q : K.Walk x y),
        (∀ f ∈ I, f ∈ K.edgeSet) ∧
        (∀ v : U, ∃! f, f ∈ I ∧ v ∈ f) ∧
        H.IsCycle ∧ H.length = u ∧ P.IsPath ∧ P.length = u - 1 ∧
        C.IsCycle ∧ C.length = k ∧
        C₁.IsCycle ∧ C₂.IsCycle ∧ C₃.IsCycle ∧
        (∀ v, v ∈ C₁.support ↔ v ≠ x ∧ v ≠ y) ∧
        (∀ v, v ∈ C₂.support ↔ v ≠ x ∧ v ≠ y) ∧
        (∀ v, v ∈ C₃.support ↔ v ≠ x ∧ v ≠ y) ∧
        Q.IsPath ∧ Q.length = 2 ∧
        [I, H.edges.toFinset, P.edges.toFinset, C.edges.toFinset,
          C₁.edges.toFinset, C₂.edges.toFinset, C₃.edges.toFinset,
          Q.edges.toFinset].Pairwise Disjoint

end Alspach

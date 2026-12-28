module

public import Joined.Recover.SectionWitness
public import Joined.SectionSequenceCoupling

@[expose] public section

open Finset Diffuse

namespace Window.Recover

noncomputable section

open scoped RealInnerProductSpace

/-- The row split, Gaussian coordinates, and retained types agree with
the carrier used in the bounded-width argument. -/
theorem section_carrier₀_split {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (hEnds : 2*σ.B i*(s.params i).r ≤ (s.params i).n)
    (hr : 0 < (s.params i).r) (hcap : 4*σ.B i ≤ 2*σ.B i*(s.params i).r)
    (τ : EndType (σ.B i)) (g : Vec (σ.middle i)) :
    g ∈ σ.carrier₀ i τ ↔
      g ∈
        sectionTypedGaussian (sectionCanonicalType (s.params i) hr (σ.B i)) sectionDiscardTypes
          (sectionSplitFamily (s.params i) (σ.B i) (s.family i))
          (fun t => (((s.params i).d-sectionTypeSize t:ℕ):ℝ)/
            ((s.params i).n-2*σ.B i*(s.params i).r:ℕ))
          (g4Sigma (s.params i)) (sectionEdgeError
            ((s.params i).n-2*σ.B i*(s.params i).r) (s.params i).r (σ.S i) σ.C₀)
          (section_widenType hcap τ) := by
  classical
  have hCounts (X : Row (s.params i).n) (j : ℕ)
      (hj : j ≤ (s.params i).n-2*σ.B i*(s.params i).r) :
      countPrefix (X.map (sectionLayout hEnds).symm.toEmbedding).toRight j = σ.midCount i j X :=
    section_midCount_split σ i j hEnds (by exact hj) X
  have hType (X : Row (s.params i).n) :
      sectionCanonicalType (s.params i) hr (σ.B i)
        (X.map (sectionLayout hEnds).symm.toEmbedding).toLeft =
          section_widenType hcap (rowEndType (s.params i).r (σ.B i) X) :=
    section_rowType_split hEnds hr hcap X
  have hRate :
      σ.midRate i τ = ((s.params i).d-sectionTypeSize (section_widenType hcap τ) : ℕ) /
        ((s.params i).n-2*σ.B i*(s.params i).r:ℕ) := by
    unfold SectionSpec.midRate
    rw [SectionSpec.middle]
    cases τ <;> rfl
  have hEdge (j : ℕ) : sectionEdgeError ((s.params i).n-2*σ.B i*(s.params i).r)
      (s.params i).r (σ.S i) σ.C₀ j = σ.e i j := by
    simp only [SectionSpec.e,sectionEdgeError,SectionSpec.middle,SectionSpec.x,edgeDist,bridgeEdgeLog,
      Nat.cast_ofNat]
  unfold sectionTypedGaussian
  split
  · rename_i hDiscard
    exact iff_false_intro (by
      rintro ⟨hSome,X,_,hX,_⟩
      have hTypeX := (hType X).trans (congrArg (section_widenType hcap) hX)
      rw [← hTypeX] at hDiscard
      unfold sectionCanonicalType at hDiscard hTypeX
      have hlarge := (sectionRowType_discard_iff _ _).mp hDiscard
      rw [sectionRowType,ite_eq_left hlarge] at hTypeX
      cases τ with
      | none => exact (by simpa using hSome : False)
      | some cs =>
        change (none : SectionCellType (σ.B i) (s.params i).r) = some _ at hTypeX
        cases hTypeX)
  · rename_i hRetain
    have hSome : τ.isSome := by
      cases τ with
      | none => exact False.elim (hRetain (by simp [section_widenType,sectionDiscardTypes,sectionRetainedTypes]))
      | some => simp
    simp only [SectionSpec.carrier₀, Set.mem_ofPred_eq, hSome, true_and, gaussianSection,
      Finset.mem_image, Finset.mem_filter, sectionSplitFamily, dite_eq_left hEnds]
    constructor
    · rintro ⟨X,hX,hτ,hPrefix⟩
      refine ⟨_, ⟨_, ⟨⟨X,hX,rfl⟩, (hType X).trans (congrArg (section_widenType hcap) hτ)⟩,rfl⟩, ?_⟩
      intro j hj
      rw [hEdge, centeredPrefix, hCounts X j hj, ← hRate]
      exact hPrefix j (by exact hj)
    · rintro ⟨Y, ⟨_, ⟨⟨X,hX,rfl⟩,hTypeX⟩,rfl⟩,hPrefix⟩
      refine ⟨X,hX,section_widenType_injective hcap ((hType X).symm.trans hTypeX),?_⟩
      intro j hj
      have hj' : j ≤ (s.params i).n-2*σ.B i*(s.params i).r := by rwa [← SectionSpec.middle]
      specialize hPrefix j hj'
      rwa [hEdge, centeredPrefix, hCounts X j hj', ← hRate] at hPrefix

end

end Window.Recover

module

public import Joined.BoundaryDeletionDrop
public import Joined.BoundaryDeviation
public import Joined.MarkedRankProjection

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

open Classical in
/-- A positive-density test cannot be covered by smaller exceptional
events. This packs the density, retained link and protection tests into
a single deletion step. -/
theorem pick_outside_exceptions {Ω I : Type*} [DecidableEq Ω] [DecidableEq I]
    (S A : Finset Ω) (I₀ : Finset I) (E : I → Ω → Prop)
    (h : (∑ i ∈ I₀, density S (E i)) < density S (· ∈ A)) :
    ∃ X ∈ S, X ∈ A ∧ ∀ i ∈ I₀, ¬ E i X := by
  classical
  by_contra! H
  have hsub : S.filter (· ∈ A) ⊆ I₀.biUnion (fun i => S.filter (E i)) := by
    intro X hX
    obtain ⟨hXS,hXA⟩ := mem_filter.mp hX
    obtain ⟨i,hi,hE⟩ := H X hXS hXA
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hXS,hE⟩⟩
  have hbound : ((S.filter (· ∈ A)).card : ℝ) ≤ ∑ i ∈ I₀, ((S.filter (E i)).card : ℝ) := by
    exact_mod_cast ((card_le_card hsub).trans card_biUnion_le)
  have hle := div_le_div_of_nonneg_right hbound (Nat.cast_nonneg (α := ℝ) S.card)
  unfold density at h
  rw [sum_div] at hle
  exact (not_le_of_gt h) hle

/-- Iterate a deletion step while retaining a finite state invariant.
The selected subsets of each part are disjoint and the invariant is
valid on their exact complement. -/
theorem iterate_rank_deletion (h : ℕ) (P : ℕ → Finset ℕ → Finset ℕ → Prop)
    (Accept : Finset ℕ → Finset ℕ → Prop) (k l : ℕ)
    (step : ∀ j < h, ∀ V W, P (j+1) V W →
      ∃ A ⊆ V, A.card = k ∧ ∃ B ⊆ W, B.card = l ∧ Accept A B ∧ P j (V \ A) (W \ B)) :
    ∀ V W, P h V W →
      ∃ X Y : Fin h → Finset ℕ,
        (∀ i, X i ⊆ V ∧ Y i ⊆ W ∧ (X i).card = k ∧ (Y i).card = l ∧ Accept (X i) (Y i)) ∧
        (∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j)) ∧
        P 0 (V \ univ.biUnion X) (W \ univ.biUnion Y) := by
  classical
  induction h with
  | zero =>
    intro V W hP
    refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    simpa using hP
  | succ h ih =>
    intro V W hP
    obtain ⟨A,hA,hAc,B,hB,hBc,hAB,hNext⟩ := step h (Nat.lt_succ_self _) V W hP
    obtain ⟨U,T,hRows,hDis,hFinal⟩ := ih
      (fun j hj => step j (hj.trans (Nat.lt_succ_self _))) (V \ A) (W \ B) hNext
    refine ⟨Fin.cons A U,Fin.cons B T,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hA (And.intro hB (And.intro hAc (And.intro hBc hAB)))
      | succ j =>
        obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hRows j
        simpa using And.intro (h₁.trans sdiff_subset)
          (And.intro (h₂.trans sdiff_subset) (And.intro h₃ (And.intro h₄ h₅)))
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
          have h₁ : Disjoint A (U j) := disjoint_left.mpr
            (fun x hx hu => (mem_sdiff.mp ((hRows j).1 hu)).2 hx)
          have h₂ : Disjoint B (T j) := disjoint_left.mpr
            (fun x hx hu => (mem_sdiff.mp ((hRows j).2.1 hu)).2 hx)
          simpa using And.intro h₁ h₂
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have h₁ : Disjoint (U i) A := disjoint_left.mpr
            (fun x hu hx => (mem_sdiff.mp ((hRows i).1 hu)).2 hx)
          have h₂ : Disjoint (T i) B := disjoint_left.mpr
            (fun x hu hx => (mem_sdiff.mp ((hRows i).2.1 hu)).2 hx)
          simpa using And.intro h₁ h₂
        | succ j =>
          have hne : i ≠ j := fun h => hij (congrArg Fin.succ h)
          simpa using hDis i j hne
    · have hUnion (Q : Finset ℕ) (F : Fin h → Finset ℕ) :
          (univ : Finset (Fin (h+1))).biUnion (Fin.cons Q F) = Q ∪ univ.biUnion F := by
        ext x
        simp only [mem_biUnion,mem_univ,true_and,mem_union]
        constructor
        · rintro ⟨i,hi⟩
          cases i using Fin.cases with
          | zero => exact Or.inl (by simpa using hi)
          | succ j => exact Or.inr ⟨j,by simpa using hi⟩
        · rintro (hQ | ⟨i,hi⟩)
          · exact ⟨0,by simpa using hQ⟩
          · exact ⟨i.succ,by simpa using hi⟩
      rw [hUnion,hUnion,← sdiff_sdiff,← sdiff_sdiff]
      exact hFinal

end WindowRanks

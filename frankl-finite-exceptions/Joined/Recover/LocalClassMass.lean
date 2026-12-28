module

public import Joined.Recover.Classes
public import Joined.Recover.RankLocalWindow
public import Joined.Recover.WidthGeometry

@[expose] public section

open Finset Classical

namespace Window.Recover

/-- Choose a class for each row, with the pure rank equal to zero and
the index in the feasible width set. -/
theorem choose_local_class {a : Parameters} {D : Family a.n} (ht : 0 < a.t)
    (hShift : Shifted D) (hAdm : Admissible a D) :
    ∃ J : Row a.n → ℕ, ∀ X ∈ D,
      J X ∈ feasibleWidths a ∧ prefixCount (width a (J X)) X=J X := by
  classical
  let P (X : Row a.n) := ∃ j, j ∈ feasibleWidths a ∧ prefixCount (width a j) X=j
  have hP (X : Row a.n) (hX : X ∈ D) : P X := by
    obtain ⟨j,hj,he,_⟩ := class_exists a D ht hShift hAdm X hX
    have hcap := card_le_card (show X ∩ initialSegment a.n (width a j) ⊆ X from inter_subset_left)
    change prefixCount (width a j) X ≤ X.card at hcap
    rw [he,hAdm.1 X hX] at hcap
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩,he⟩
  refine ⟨fun X => if h : P X then h.choose else 0,fun X hX => ?_⟩
  simp only [dite_eq_left (hP X hX)]
  exact (hP X hX).choose_spec

/-- The loss from excluding the distant pure widths is bounded by the
sum of their atoms. -/
theorem distant_class_count {a : Parameters} {D : Family a.n} (hD : D ⊆ slice a.n a.d)
    (J : Row a.n → ℕ) (hJ : ∀ X ∈ D, J X ∈ feasibleWidths a ∧
      prefixCount (width a (J X)) X=J X) (ρ : ℝ) :
    ((D.filter (fun X => ((2 : ℕ) : ℝ)*ρ*a.w < |(width a (J X) : ℝ)-a.w|)).card : ℝ)
      ≤ distantAtomMass a ρ := by
  classical
  let T := (feasibleWidths a).filter
    (fun j => ((2 : ℕ) : ℝ)*ρ*a.w < |(width a j : ℝ)-a.w|)
  let S := D.filter (fun X => ((2 : ℕ) : ℝ)*ρ*a.w < |(width a (J X) : ℝ)-a.w|)
  let R (j : ℕ) := (Split.pure a j).rank 0
  have hsub : S ⊆ T.biUnion R := by
    intro X hX
    obtain ⟨hx,hfar⟩ := mem_filter.mp hX
    obtain ⟨hj,he⟩ := hJ X hx
    apply mem_biUnion.mpr
    refine ⟨J X,mem_filter.mpr ⟨hj,hfar⟩,mem_filter.mpr ⟨hD hx,?_⟩⟩
    change ((prefixCount (width a (J X)) X : ℕ) : ℤ)-(J X : ℤ)=0
    rw [he,sub_self]
  have hc : S.card ≤ ∑ j ∈ T, (R j).card :=
    (card_le_card hsub).trans (card_biUnion_le)
  have hc' : (S.card : ℝ) ≤ ∑ j ∈ T, ((R j).card : ℝ) := by exact_mod_cast hc
  change (S.card : ℝ) ≤ ∑ j ∈ T, pureAtom a j
  refine hc'.trans_eq (sum_congr rfl ?_)
  intro j hj
  have hf := mem_filter.mp (mem_filter.mp hj).1
  exact_mod_cast pure_rank_count a (by have := mem_range.mp hf.1; omega) hf.2

end Window.Recover

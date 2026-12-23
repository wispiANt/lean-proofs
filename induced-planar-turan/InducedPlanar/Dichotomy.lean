module

public import InducedPlanar.Classification
public import Papers.arxiv_2604_25829.SuffConditions

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829

namespace PlanarTuran

variable {V : Type*} {F : SimpleGraph V}

theorem outside_no_four (h : ¬ InClass F) (h4 : ¬ (⊤ : SimpleGraph (Fin 4)) ⊑ F)
    (n : ℕ) (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n F = 3*n-6 := by
  classical
  have suff := inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient (F := F)
  by_cases hclaw : F.IsClawFree
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) _) ?_
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n-2))
      (by simp; omega) (isTopologicallyPlanar_joinK2Path (n-2)) ?_ ?_
    · rintro ⟨p⟩
      apply h
      refine inClass_of_join p p.injective ?_ ?_ (cliqueFree_iff_isEmpty_copy_top_fin.mpr ⟨fun c => h4 ⟨c⟩⟩) hclaw
      · intro a i hi x hx
        apply p.map_rel_iff.mp
        have hn' := p.injective.ne hx
        rw [hi] at hn' ⊢
        cases he : p x with
        | inl j =>
          rw [he] at hn'
          exact joinK2Path_adj_inl.mpr (fun e => hn' (congrArg Sum.inl e.symm))
        | inr j => exact joinK2Path_adj_inl_inr _ _
      · intro x y i j hi hj
        rw [← p.map_rel_iff, hi, hj, joinK2Path_adj_inr]
    · rw [joinK2Path_ncard_edgeSet (by omega)]
      omega
  · exact suff.2.2.1 hclaw n (by omega)

theorem outside (h : ¬ InClass F) (n : ℕ) (hn : 6 ≤ n) :
    inducedPlanarExtremalNumber n F = 3*n-6 := by
  by_cases h4 : (⊤ : SimpleGraph (Fin 4)) ⊑ F
  · exact inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient.1 h4 n (.inr hn)
  exact outside_no_four h h4 n (by omega)

/-- An integer denominator for the positive rational gap 1/C. -/
def Gap (F : SimpleGraph V) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n, C * inducedPlanarExtremalNumber n F + n ≤ C * (3*n)

def Often (F : SimpleGraph V) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, inducedPlanarExtremalNumber n F = 3*n-6

theorem Gap.not_often (hg : Gap F) : ¬ Often F := by
  obtain ⟨C,_,h⟩ := hg
  intro ho
  obtain ⟨n,hn,he⟩ := ho (6*C+6)
  specialize h n
  rw [he,Nat.mul_sub] at h
  omega

theorem outside_often (h : ¬ InClass F) : Often F :=
  fun N => ⟨max N 6, le_max_left _ _, outside h _ (le_max_right _ _)⟩

theorem Gap.inClass (h : Gap F) : InClass F := by
  by_contra he
  exact h.not_often (outside_often he)

theorem classification_of_inside (inside : InClass F → Gap F) :
    (InClass F ↔ Gap F) ∧ (¬ InClass F ↔ Often F) ∧
    (¬ InClass F ↔ ∀ n ≥ 6, inducedPlanarExtremalNumber n F = 3*n-6) := by
  refine ⟨⟨inside,Gap.inClass⟩,⟨outside_often,fun o h => (inside h).not_often o⟩,
    ⟨outside,fun he h => (inside h).not_often ?_⟩⟩
  exact fun N => ⟨max N 6, le_max_left _ _,he _ (le_max_right _ _)⟩

end PlanarTuran

module

public import FT.Counts

@[expose] public section

/-! Count incident flags using the duality between points and hyperplanes. -/
noncomputable section
open Module Finset
open scoped Classical

namespace FT
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ}

theorem star_card_ann (A : Submodule K V) (hk : k ≤ finrank K V) :
    (star k A).card = (inside (finrank K V - k) A.dualAnnihilator).card := by
  refine card_equiv (annGr hk) fun B => ?_
  simp only [inside, star, mem_filter, mem_univ, true_and]
  exact Subspace.dualAnnihilator_le_dualAnnihilator_iff.symm

theorem hyperplanes_ambient_card (A : Submodule K V) (hk : k + 1 = finrank K V) :
    ((star k A).card : ℝ) = qnum (Fintype.card K) (finrank K V - finrank K A) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  rw [star_card_ann A (by omega), show finrank K V - k = 1 by omega, points_card,
    show finrank K A.dualAnnihilator = finrank K V - finrank K A by omega]

theorem hyperplanes_card (C A : Submodule K V) (h : A ≤ C) (hk : k + 1 = finrank K C) :
    ((univ.filter (fun B : Gr K V k => A ≤ B.val ∧ B.val ≤ C)).card : ℝ) =
      qnum (Fintype.card K) (finrank K C - finrank K A) := by
  have he : (A.comap C.subtype).map C.subtype = A := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr h]
  have hr : finrank K (A.comap C.subtype) = finrank K A := by
    rw [← C.finrank_map_subtype_eq, he]
  rw [← hr, ← hyperplanes_ambient_card (A.comap C.subtype) hk]
  congr 1
  symm
  refine card_bij (fun B _ => ⟨B.val.map C.subtype,
    (C.finrank_map_subtype_eq _).trans B.property⟩) ?_ ?_ ?_
  · intro B hb
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact he.ge.trans (Submodule.map_mono (mem_filter.mp hb).2)
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
  · intro B _ D _ heq
    exact Subtype.ext (Submodule.map_injective_of_injective C.subtype_injective
      (congrArg Subtype.val heq))
  · intro B hb
    obtain ⟨hl,hu⟩ := (mem_filter.mp hb).2
    have hmap : (B.val.comap C.subtype).map C.subtype = B.val := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hu]
    refine ⟨⟨B.val.comap C.subtype, ?_⟩,
      mem_filter.mpr ⟨mem_univ _,Submodule.comap_mono hl⟩, Subtype.ext hmap⟩
    rw [← C.finrank_map_subtype_eq, hmap, B.property]

theorem hyperplane_total (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hk : k + 1 = finrank K V) :
    (Fintype.card (Gr K V k) : ℝ) = qnum (Fintype.card K) (finrank K V) := by
  rw [Fintype.card_congr (annGr (show k ≤ finrank K V by omega)),
    show finrank K V - k = 1 by omega, gr_one_card, Subspace.dual_finrank_eq]

theorem extensions_card (A : Submodule K V) (hk : k = finrank K A + 1) :
    ((star k A).card : ℝ) = qnum (Fintype.card K) (finrank K V - finrank K A) := by
  by_cases h : k ≤ finrank K V
  · have hA := Subspace.finrank_add_finrank_dualAnnihilator_eq A
    rw [star_card_ann A h, inside_card, hyperplane_total _ _ (by omega),
      show finrank K A.dualAnnihilator = finrank K V - finrank K A by omega]
  · have he : star k A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B _
      exact h (B.property ▸ B.val.finrank_le)
    rw [he, card_empty, Nat.cast_zero, show finrank K V - finrank K A = 0 by omega, qnum_zero]

end FT

module

public import GeneralPosition.Statements

@[expose] public section

open Module Set
namespace Cascade

variable {I E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Eliminate a dependent generator by subtracting a multiple of a relation. -/
theorem conic_drop [Fintype I] (v : I → E) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ¬ LinearIndependent ℝ v) :
    ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ (∃ i, b i = 0) ∧
      ∑ i, b i • v i = ∑ i, w i • v i := by
  classical
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  obtain ⟨g,hg,hp⟩ : ∃ g : I → ℝ, ∑ j, g j • v j = 0 ∧ 0 < g i := by
    rcases hi.lt_or_gt with h | h
    · exact ⟨fun j => -a j, by simp [Finset.sum_neg_distrib,ha], neg_pos.mpr h⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨j,hj,hm⟩ := (Finset.univ.filter fun l => 0 < g l).exists_min_image
    (fun l => w l / g l) ⟨i,by simp [hp]⟩
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨fun l => w l - w j / g j * g l, ?_, ⟨j,by simp [hj'.ne']⟩, ?_⟩
  · intro l
    apply sub_nonneg.mpr
    by_cases hl : 0 < g l
    · exact (le_div_iff₀ hl).mp (hm l (by simp [hl]))
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw j) hj'.le)
        (not_lt.mp hl)).trans (hw l)
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hg,
      smul_zero, sub_zero]

theorem conic_reduce {α : Type} (S : Set α) [Fintype ↥S]
    (v : ↥S → E) (w : ↥S → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (T : Set α) (h : T ⊆ S) (_ : Fintype ↥T) (b : ↥T → ℝ),
      T.ncard ≤ finrank ℝ E ∧ (∀ i, 0 ≤ b i) ∧
      ∑ i, b i • v (inclusion h i) = ∑ i, w i • v i := by
  classical
  by_cases hc : S.ncard ≤ finrank ℝ E
  · exact ⟨S,Subset.rfl,inferInstance,w,hc,hw,rfl⟩
  have hd : ¬ LinearIndependent ℝ v := fun h => hc (by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact h.fintype_card_le_finrank)
  obtain ⟨b,hb,⟨i,hi⟩,he⟩ := conic_drop v w hw hd
  let T := S \ {i.val}
  have ht : T ⊆ S := sdiff_subset
  let _ := ((Set.toFinite S).subset ht).fintype
  obtain ⟨U,hu,inst,a,hc',ha,he'⟩ := conic_reduce T (v ∘ inclusion ht)
    (b ∘ inclusion ht) (fun j => hb _)
  refine ⟨U,hu.trans ht,inst,a,hc',ha,he'.trans (Eq.trans ?_ he)⟩
  refine Fintype.sum_of_injective (inclusion ht) (inclusion_injective ht) _ _
    (fun j hj => ?_) (fun _ => rfl)
  have hj' : j = i := by
    by_contra hn
    exact hj ⟨⟨j.val,j.property,fun e => hn (Subtype.ext e)⟩,rfl⟩
  simp [hj',hi]
termination_by S.ncard
decreasing_by
  apply Set.ncard_lt_ncard
  exact ⟨ht,fun h => (h i.property).2 rfl⟩
  exact Set.toFinite S

end Cascade

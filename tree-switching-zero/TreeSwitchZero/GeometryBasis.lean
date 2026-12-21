module

public import TreeSwitchZero.GeometryDual

@[expose] public section


/-!
# Choosing a basis and a nonzero numerator

Take a maximal independent sublist of the linear arrangement. Its
complement product is a nonzero numerator. Dropping one basis label
and adjoining q gives the basis in Wu–Yang (8).
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial Finset Submodule Module
noncomputable section
variable {ι K V : Type} [Field K]
variable {s : Finset ι} {a : ι → MvPolynomial V K} {q : MvPolynomial V K}

lemma lin_finrank [Fintype V] : finrank K (Lin V K) = Fintype.card V := by
  classical
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrArg (eval fun j => if j = i then (1 : K) else 0) hc
  simpa [smul_eq_C_mul] using he

lemma basis_sublist (ha : ∀ i ∈ s, a i ∈ Lin V K)
    (hsp : Lin V K ≤ span K (a '' (s : Set ι))) :
    ∃ B ⊆ s, B.card = finrank K (Lin V K) ∧ LinearIndepOn K a (B : Set ι) ∧
      Lin V K = span K (a '' (B : Set ι)) := by
  obtain ⟨b, hbs, _, hb, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a) (Set.empty_subset (s : Set ι))
  have he : Lin V K = span K (a '' b) := by
    refine le_antisymm (hsp.trans (span_le.mpr hb)) (span_le.mpr ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact ha _ (hbs hi)
  have hf := s.finite_toSet.subset hbs
  refine ⟨hf.toFinset, ?_, ?_, ?_, ?_⟩
  · exact fun i h => hbs (hf.mem_toFinset.mp h)
  · rw [he, finrank_span_set_eq_ncard hi.id_image, hi.injOn.ncard_image,
      Set.ncard_eq_toFinset_card _ hf]
  · simpa using hi
  · simpa using he

variable [DecidableEq ι]

theorem exists_numerator (ha : ∀ i ∈ s, a i ∈ Lin V K) (hn : ∀ i ∈ s, a i ≠ 0)
    (hsp : Lin V K ≤ span K (a '' (s : Set ι))) : ∃ p ∈ numerators s a, p ≠ 0 := by
  obtain ⟨B, hs, hc, _, he⟩ := basis_sublist ha hsp
  refine ⟨∏ i ∈ s \ B, a i, subset_span ⟨B, hs, hc, he.le, rfl⟩, ?_⟩
  exact prod_ne_zero_iff.mpr fun i hi => hn _ (mem_sdiff.mp hi).1

theorem critical_basis [Fintype V] [Nonempty V] (ha : ∀ i ∈ s, a i ∈ Lin V K)
    (hsp : Lin V K ≤ span K (a '' (s : Set ι))) (hq : Generic (Lin V K) s a q) :
    ∃ I ⊆ s, I.card + 1 = finrank K (Lin V K) ∧ LinearIndepOn K a (I : Set ι) ∧
      Lin V K = span K (insert q (a '' (I : Set ι))) := by
  obtain ⟨B, hs, hc, hb, _⟩ := basis_sublist ha hsp
  have hp : 0 < B.card := by rw [hc, lin_finrank]; exact Fintype.card_pos
  obtain ⟨i, hi⟩ := card_pos.mp hp
  let I := B.erase i
  have hI : I ⊆ s := (erase_subset _ _).trans hs
  have hi' : LinearIndepOn K a (I : Set ι) := hb.mono (coe_subset.mpr (erase_subset _ _))
  have hn : I.card + 1 = finrank K (Lin V K) := by
    rw [show I = B.erase i from rfl, card_erase_of_mem hi]
    omega
  refine ⟨I, hI, hn, hi', ?_⟩
  have hout := hq.outside hI (by omega)
  have := Module.Finite.span_of_finite K (Set.finite_range (X : V → MvPolynomial V K))
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro z (rfl | ⟨j, hj, rfl⟩)
    · exact hq.1
    exact ha _ (hI hj)
  rw [finrank_span_set_eq_ncard (hi'.id_image.id_insert hout),
    Set.ncard_insert_of_notMem (fun h => hout (subset_span h)) (I.finite_toSet.image a),
    hi'.injOn.ncard_image, Set.ncard_coe_finset, hn]

end
end TreeSwitchZero.Substitution

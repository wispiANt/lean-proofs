module

public import TreeSwitchZero.BasisExchange
public import TreeSwitchZero.ExchangeFlatInduction
public import TreeSwitchZero.LinearDet

@[expose] public section


/-! Removing a prescribed label from a basis leaves an independent
hyperplane. Adjoining a generic reference form spans again. -/
namespace TreeSwitchZero.Residue.Forms
open Submodule Substitution Finset Module
variable {I : Type} [Fintype I] [DecidableEq I]

lemma start_list (A : Paired I) (B : Finset (Label I)) (b : Label I) (r : Col I)
    (q : Pol (Col I)) (hq : Generic (Lin (Col I) ℝ) univ (arrangement A) q)
    (hc : B.card = Fintype.card (Col I))
    (hs : Lin (Col I) ℝ ≤ span ℝ (arrangement A '' (B : Set (Label I)))) (hb : b ∈ B) :
    ∃ l : List (Label I), l.length = Fintype.card (Directions r) ∧ l.Nodup ∧
      B = insert b l.toFinset ∧ arrangement A b ∉ Flat.space (arrangement A) l ∧
      Lin (Col I) ℝ ≤ span ℝ (insert q (arrangement A '' {i | i ∈ l})) := by
  obtain ⟨C,hC,hc',hi,_⟩ := basis_sublist (fun i _ => arrangement_lin A i) hs
  have he := eq_of_subset_of_card_le hC (by rw [hc',lin_finrank,hc])
  subst C
  let D := B.erase b
  have hD : D.card + 1 = Fintype.card (Col I) := (card_erase_add_one hb).trans hc
  have hd : D.card = Fintype.card (Directions r) := by
    have eq := Fintype.card_congr (columnEquiv r)
    change Fintype.card (Unit ⊕ Directions r) = Fintype.card (Col I) at eq
    rw [Fintype.card_sum,Fintype.card_unit] at eq
    omega
  have hdi : LinearIndepOn ℝ (arrangement A) (D : Set (Label I)) :=
    hi.mono (coe_subset.mpr (erase_subset _ _))
  refine ⟨D.toList, by simpa using hd, nodup_toList _, by simp [D,hb], ?_, ?_⟩
  · have e : {a | a ∈ D.toList} = (B : Set (Label I)) \ {b} := by ext; simp [D,and_comm]
    rw [Flat.space,e]
    exact hi.notMem_span hb
  have hout := hq.outside (subset_univ D) (by rw [lin_finrank];omega)
  have := Module.Finite.span_of_finite ℝ
    (Set.finite_range (MvPolynomial.X : Col I → Pol (Col I)))
  have eq : span ℝ (insert q (arrangement A '' (D : Set (Label I)))) = Lin (Col I) ℝ := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro z (rfl | ⟨i, _,rfl⟩)
      · exact hq.1
      · exact arrangement_lin A _
    rw [finrank_span_set_eq_ncard (hdi.id_image.id_insert hout),
        Set.ncard_insert_of_notMem (fun h => hout (subset_span h)) (D.finite_toSet.image _),
        hdi.injOn.ncard_image, Set.ncard_coe_finset,lin_finrank,hD]
  simpa using eq.ge

end TreeSwitchZero.Residue.Forms

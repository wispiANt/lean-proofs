module

public import Joined.PairProjectionFields
public import Joined.RoundingFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

abbrev PairFieldIndex (M : ℕ) :=
  {z : ℤ // z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ))} ⊕
    {j : ℤ // j ∈ Ioc (-(M : ℤ)) (M : ℤ)}

noncomputable def signedPairRankField {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) : PairFieldIndex M → HiddenField a :=
  Sum.elim (fun z => pairContainingField f z.val) (fun j =>
    { pairAvoidingField f j.val with
      test := fun X => -private_rank_mean f j.val X
      center := -(if j.val ≤ 0 then 1 else 0) })

theorem conditional_rows_test_update {a : Parameters} (b : Split a)
    (F : HiddenField a) (test : Row a.n → ℝ) (center : ℝ) (X : Row a.n) :
    ({F with test := test, center := center} : HiddenField a).conditionalRows b X =
      F.conditionalRows b X := by
  cases F with
  | mk mode inside outside oldTest oldCenter =>
    cases mode <;> rfl

private theorem signed_avoiding_value {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (j : {j : ℤ // j ∈ Ioc (-(M : ℤ)) (M : ℤ)}) (X : Row a.n) :
    (signedPairRankField f (.inr j)).value b X = -(pairAvoidingField f j.val).value b X := by
  have hRows : (signedPairRankField f (.inr j)).conditionalRows b X =
      (pairAvoidingField f j.val).conditionalRows b X :=
    conditional_rows_test_update b (pairAvoidingField f j.val) _ _ X
  rw [HiddenField.value,HiddenField.value,hRows]
  simp only [Window.expectation,signedPairRankField,Sum.elim_inr,sum_neg_distrib,neg_div,pairAvoidingField]

private theorem finite_subtype_sum {α : Type*} (S : Finset α) (g : α → ℝ) :
    (∑ x : S, g x.val) = ∑ x ∈ S, g x := by
  classical
  rw [show (univ : Finset S) = S.attach by ext x; simp, sum_attach]

/-- The actual pair projection is a rounding field sequence, using
the containing and signed avoiding tests already present in the
projection and one deterministic centering constant. -/
noncomputable def pairRoundingFields (D : PairCutoffSequence) : RoundingFieldSequence D where
  count i := Fintype.card (PairFieldIndex (D.M i))
  field i j := signedPairRankField (D.tests i) ((Fintype.equivFin _).symm j)
  constant i :=
    -(∑ z ∈ Ioc (-2*(D.M i : ℤ)) (2*(D.M i : ℤ)), (pairContainingField (D.tests i) z).center)+
      ∑ j ∈ Ioc (-(D.M i : ℤ)) (D.M i : ℤ), (pairAvoidingField (D.tests i) j).center

/-- Evaluation of the rounding field sequence gives the unchanged
central or stopped pair projection field. -/
theorem pair_rounding_fields_value (D : PairCutoffSequence) (i : ℕ) (X : Row (D.s.params i).n) :
    (pairRoundingFields D).value i X = pairProjectionFieldValue (D.tests i) X := by
  let b := Split.pure (D.s.params i) (D.K i)
  let f := D.tests i
  unfold RoundingFieldSequence.value pairRoundingFields
  dsimp only
  let p (j : PairFieldIndex (D.M i)) := (signedPairRankField f j).value b X
  have h := Equiv.sum_comp (Fintype.equivFin (PairFieldIndex (D.M i))).symm p
  change _ + (∑ j, p ((Fintype.equivFin (PairFieldIndex (D.M i))).symm j)) = _
  rw [h,Fintype.sum_sum_type]
  simp only [p,signed_avoiding_value,Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]
  change _ + ((∑ z : ↥(Ioc (-2*(D.M i : ℤ)) (2*(D.M i : ℤ))),
    (pairContainingField f z.val).value b X) -
      (∑ j : ↥(Ioc (-(D.M i : ℤ)) (D.M i : ℤ)), (pairAvoidingField f j.val).value b X)) = _
  rw [finite_subtype_sum (Ioc (-2*(D.M i : ℤ)) (2*(D.M i : ℤ)))
      (fun z => (pairContainingField f z).value b X),
    finite_subtype_sum (Ioc (-(D.M i : ℤ)) (D.M i : ℤ))
      (fun j => (pairAvoidingField f j).value b X)]
  simp only [pairProjectionFieldValue,sum_sub_distrib,b,f]
  ring

end WindowRanks

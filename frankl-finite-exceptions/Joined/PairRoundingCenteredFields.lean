module

public import Joined.PairRoundingFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The constant in the pair representation exactly centers the
individual signed fields. -/
theorem pair_rounding_sum_centered (D : PairCutoffSequence) (i : ℕ) (X : Row (D.s.params i).n) :
    let b := Split.pure (D.s.params i) (D.K i)
    let f := D.tests i
    pairProjectionFieldValue f X =
      ∑ j : PairFieldIndex (D.M i), ((signedPairRankField f j).value b X-(signedPairRankField f j).center) := by
  classical
  intro b f
  rw [← pair_rounding_fields_value D i X]
  unfold RoundingFieldSequence.value pairRoundingFields
  dsimp only
  let G (j : PairFieldIndex (D.M i)) := signedPairRankField f j
  have hS :
      (∑ j : Fin (Fintype.card (PairFieldIndex (D.M i))),
        (G ((Fintype.equivFin (PairFieldIndex (D.M i))).symm j)).value b X) =
      ∑ j, (G j).value b X :=
    Equiv.sum_comp (Fintype.equivFin (PairFieldIndex (D.M i))).symm (fun j => (G j).value b X)
  rw [sum_sub_distrib]
  change _ + (∑ j : Fin (Fintype.card (PairFieldIndex (D.M i))),
        (G ((Fintype.equivFin (PairFieldIndex (D.M i))).symm j)).value b X) =
    (∑ j, (G j).value b X)-(∑ j, (G j).center)
  rw [hS]
  have hCenter : (∑ j : PairFieldIndex (D.M i), (G j).center) =
      (∑ z ∈ Ioc (-2*(D.M i : ℤ)) (2*(D.M i : ℤ)), (pairContainingField f z).center)-
      (∑ z ∈ Ioc (-(D.M i : ℤ)) (D.M i : ℤ), (pairAvoidingField f z).center) := by
    rw [Fintype.sum_sum_type]
    change ((∑ z : ↥(Ioc (-2*(D.M i : ℤ)) (2*(D.M i : ℤ))), (pairContainingField f z.val).center) +
      (∑ z : ↥(Ioc (-(D.M i : ℤ)) (D.M i : ℤ)), -(pairAvoidingField f z.val).center)) = _
    rw [sum_neg_distrib,← sub_eq_add_neg]
    congr 1
    · rw [show (univ : Finset ↥(Ioc (-2*(D.M i : ℤ)) (2*(D.M i : ℤ)))) =
        (Ioc (-2*(D.M i : ℤ)) (2*(D.M i : ℤ))).attach by ext x; simp]
      exact sum_attach _ (fun z => (pairContainingField f z).center)
    · rw [show (univ : Finset ↥(Ioc (-(D.M i : ℤ)) (D.M i : ℤ))) =
        (Ioc (-(D.M i : ℤ)) (D.M i : ℤ)).attach by ext x; simp]
      exact sum_attach _ (fun z => (pairAvoidingField f z).center)
  rw [hCenter]
  change -_+_+_ = _-(_-_)
  ring

end WindowRanks

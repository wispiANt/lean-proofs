module

public import Joined.PairRoundingValidity
public import Joined.RoundingFieldBoxGeometry

@[expose] public section

open Finset Window Filter

namespace WindowRanks

/-- The actual sequence-level hidden-field hypotheses give the
finite box predicates for the signed rank coordinate family. -/
theorem pair_rounding_box_inputs (D : PairCutoffSequence) (R : ℕ → ℝ)
    (c : ℝ)
    (h : ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      ∀ j : Fin ((pairRoundingFields D).count i),
      let F := (pairRoundingFields D).field i j
      (∀ A, |F.test A| ≤ 1) ∧
      c*(D.K i : ℝ) ≤ F.insideSize ∧ c*(D.K i : ℝ) ≤ F.outsideSize ∧
      ∀ X : Row (D.s.params i).n,
        |(prefixCount b.m X : ℝ)-D.K i| ≤ R i →
        |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R i →
        (F.conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
          (c*(D.K i : ℝ) ≤ (F.insideSize : ℝ)-prefixCount b.m X ∧
            c*(b.g : ℝ) ≤ (F.outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
          (c*(D.K i : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-F.insideSize ∧
            c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-F.outsideSize) F.mode) :
    ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      let f := D.tests i
      (∀ j : PairFieldIndex (D.M i), ∀ X, |(signedPairRankField f j).test X| ≤ 1) ∧
      ∀ j : PairFieldIndex (D.M i), let F := signedPairRankField f j
        ∀ X : Row (D.s.params i).n,
        |(prefixCount b.m X : ℝ)-b.K| ≤ R i →
        |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R i →
        (F.conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
          (c*(b.K : ℝ) ≤ (F.insideSize : ℝ)-prefixCount b.m X ∧
            c*(b.g : ℝ) ≤ (F.outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
          (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-F.insideSize ∧
            c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-F.outsideSize) F.mode := by
  filter_upwards [h] with i hi
  let b := Split.pure (D.s.params i) (D.K i)
  let f := D.tests i
  let e := Fintype.equivFin (PairFieldIndex (D.M i))
  have hEquiv (j : PairFieldIndex (D.M i)) : (pairRoundingFields D).field i (e j) =
      signedPairRankField f j := by
    change signedPairRankField f (e.symm (e j)) = _
    rw [Equiv.symm_apply_apply]
  constructor
  · intro j X
    have H := (hi (e j)).1 X
    rwa [hEquiv] at H
  · intro j
    dsimp only
    intro X hx hy
    have H := (hi (e j)).2.2.2 X hx hy
    rw [hEquiv] at H
    refine ⟨H.1,?_⟩
    change HiddenFieldMode.rec (motive := fun _ => Prop) _ _ (signedPairRankField f j).mode
    have hMode := H.2
    generalize (signedPairRankField f j).mode = mode at hMode ⊢
    cases mode <;> exact hMode

end WindowRanks

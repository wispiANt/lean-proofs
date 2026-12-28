module

public import Kernels

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}
    {R : ℝ → ℝ} {z : Prices}

lemma Shape.dominate (h : Shape C R z) (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {U : Finset V} (hu : U.card < r) (L : List V) (t : V → ℝ) :
    paddedBill C R T w π U L z t - W r (π (forced π U L t ∅)) ≤
      ∑ S ∈ T, account C T w π U L (startCost C R z) (endCost C R z) S t := by
  rw [accounts_eq hπ hw hu L _ _ h.reg]
  let P := pad r U
  let Q := fun J : Finset (Slots r U) => forced π U L t J.toLeft
  let p := fun J => π (Q J)
  let m := fun J => overlap r T w (Q J) (p J) (C.h (p J)) (C.τ (p J)) U
  let u := padded (D := Dummies r U) (fun J => C.h (π (forced π U L t J)))
    (fun J i => 1-C.h (threshold π t i J (outsideOrder U L t)))
  have hp : P.card = r-1 := pad_card hu
  change bill C R P p m u (fun J => z J.card (p J)) - W r (π (forced π U L t ∅)) ≤
    (∑ J ∈ P.powerset, endCost C R z J.card (p J) * m J) +
    ∑ J ∈ P.powerset, ∑ i ∈ P \ J, thresholdCost π U L (startCost C R z) t J i
  unfold bill
  dsimp only
  have he : p ∅ = π (forced π U L t ∅) := by
    have hz : (∅ : Finset (Slots r U)).toLeft = ∅ := by ext; simp
    simp [p,Q,hz]
  rw [W,he,add_assoc,add_sub_cancel_left]
  refine add_le_add (le_of_eq (sum_congr rfl fun J hj => ?_)) (sum_le_sum fun J hj => ?_)
  · rw [card_sdiff_of_subset (mem_powerset.mp hj),hp]
    unfold endCost weight
    ring
  · have hJ := mem_powerset.mp hj
    refine sum_le_sum fun i hi => ?_
    have hk := card_le_card (insert_subset (mem_sdiff.mp hi).1 hJ)
    rw [hp,card_insert_of_notMem (mem_sdiff.mp hi).2] at hk
    rw [hp]
    change boundary C J.card (p (insert i J)) - boundary C J.card (p J) +
        weight C J.card (p J) * early (P \ J) (u J) (1-C.h (p J))
          (z J.card (p J)) (R (p J)) i ≤ _
    unfold early
    rw [card_sdiff_of_subset hJ,hp]
    cases i with
    | inl i =>
      let b := threshold π t i J.toLeft (outsideOrder U L t)
      have he' : p (insert (Sum.inl i) J) =
          π (forced π U L t (insert i J.toLeft)) := by simp [p,Q]
      have hb : b ≤ p (insert (Sum.inl i) J) := by
        rw [he']
        exact threshold_le_forced (hπ.anti hw) (schedule_ordered _ _) _ _
      have h0 : 0 < b := threshold_pos (fun A => (hπ A).1.1) _ _ _
      have h1 := (hπ (Q (insert (Sum.inl i) J))).1
      exact add_le_add (sub_le_sub_right (h.boundary_anti J.card
        ⟨h0.le,hb.trans_lt h1.2⟩ ⟨h1.1.le,h1.2⟩ hb) _) le_rfl
    | inr i =>
      have he' : p (insert (Sum.inr i) J) = p J := by simp [p,Q]
      have hu' : u J (Sum.inr i) = 1-C.h (p J) := rfl
      have hz := pow_le_pow_left₀ (survival_nn C (Set.Ioo_subset_Icc_self (hπ (Q J)).1))
        (h.cut J.card (by omega) (p J) (hπ _).1) (r-1-J.card)
      rw [he',hu',sub_self,sub_self,max_eq_left (sub_nonpos.mpr hz)]
      simp [thresholdCost]

end TwoColours

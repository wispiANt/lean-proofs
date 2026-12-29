module

public import GeneralPosition.Repeats

@[expose] public section

open Finset Classical
namespace Cascade.Binary
variable {α β γ : Type} {m t c D : ℕ}

theorem unspent [DecidableEq β] [DecidableEq γ] (B : Finset α) (obj : α → Finset (γ ⊕ β))
    (hs : ∀ y ∈ B, (obj y).card ≤ 3) (hb : B.card ≤ t*m)
    (U : Finset β) (hu : 2*D ≤ c*U.card) (ht : c*t ≤ D) (hm : 0 < m) :
    5*D ≤ 3*c*(U.filter fun u =>
      (B.filter fun y => Sum.inr u ∈ obj y).card < 9*m).card := by
  let p := fun u => (B.filter fun y => Sum.inr u ∈ obj y).card < 9*m
  let V := U.filter fun u => ¬p u
  have hh : V.card*(9*m) ≤ B.card*3 := by
    rw [← smul_eq_mul,← sum_const]
    conv_rhs => rw [← smul_eq_mul,← sum_const]
    apply le_trans (b := ∑ u ∈ V, (B.filter fun y => Sum.inr u ∈ obj y).card)
    · exact sum_le_sum fun u h => le_of_not_gt (mem_filter.mp h).2
    rw [swap_count V B (fun u y => Sum.inr u ∈ obj y)]
    apply sum_le_sum
    intro y hy
    apply le_trans _ (hs y hy)
    exact card_le_card_of_injOn Sum.inr (fun u hu => (mem_filter.mp hu).2) Sum.inr_injective.injOn
  have hl : 3*V.card ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ hm
    linarith only [hh,hb]
  have hc := Nat.mul_le_mul_left c hl
  have he : (U.filter p).card+V.card = U.card := card_filter_add_card_filter_not ..
  change 5*D ≤ 3*c*(U.filter p).card
  linarith only [hu,ht,hc,congrArg (fun z => c*z) he]

theorem room [DecidableEq β] {I : Finset α} (B : Finset β) (M : α → Finset β)
    (hsep : (I : Set α).PairwiseDisjoint M) (h : B.card < I.card*m) :
    ∃ i ∈ I, (M i ∩ B).card < m := by
  by_contra! he
  let W := fun i => M i ∩ B
  have hdis : (I : Set α).PairwiseDisjoint W := fun _ ha _ hb hn =>
    (hsep ha hb hn).mono inter_subset_left inter_subset_left
  have hle : I.biUnion W ⊆ B := biUnion_subset.mpr fun _ _ => inter_subset_right
  apply h.not_ge
  apply le_trans _ (card_le_card hle)
  rw [card_biUnion hdis,← smul_eq_mul,← sum_const]
  exact sum_le_sum he

theorem added [DecidableEq β] [DecidableEq γ] {B : Finset β} {obj : β → Finset γ} {y : β} (hy : y ∉ B)
    {A : Finset γ} {z : γ} (h : (B.filter fun b => z ∈ obj b).card ≤ m)
    (h' : z ∈ A → (B.filter fun b => z ∈ obj b).card < m) :
    ((insert y B).filter fun b => z ∈ Function.update obj y A b).card ≤ m := by
  rw [filter_insert,Function.update_self,filter_congr (show ∀ b ∈ B,
    (z ∈ Function.update obj y A b) ↔ (z ∈ obj b) from fun b hb => by
      rw [Function.update_of_ne (show b ≠ y from fun e => hy (e ▸ hb))])]
  split
  · rename_i hz
    exact (card_insert_le _ _).trans (h' hz)
  exact h

end Cascade.Binary

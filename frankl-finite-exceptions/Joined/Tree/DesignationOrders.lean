module

public import Joined.MergerPoolSampling
public import Joined.Tree.DesignationEvents
public import Joined.Tree.DesignationMarginal

@[expose] public section

open Finset LastTools Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem expect_uniform_fibres {α β : Type*} (S : Finset α) (T : Finset β)
    (r : α → β → Prop) [DecidableRel r] (c : ℕ)
    (hc : ∀ x ∈ S, (T.filter (r x)).card = c) (f : α × β → ℝ) :
    (𝔼 xy ∈ (S ×ˢ T).filter (fun xy => r xy.1 xy.2), f xy) =
      𝔼 x ∈ S, 𝔼 y ∈ T.filter (r x), f (x,y) := by
  have hsum (g : α × β → ℝ) :
      (∑ xy ∈ (S ×ˢ T).filter (fun xy => r xy.1 xy.2), g xy) =
        ∑ x ∈ S, ∑ y ∈ T.filter (r x), g (x,y) := by
    simp_rw [sum_filter, sum_product]
  have hcard : (((S ×ˢ T).filter (fun xy => r xy.1 xy.2)).card : ℝ) = S.card * c := by
    have h := hsum (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [sum_congr rfl (fun x hx => congrArg (fun a : ℕ => (a : ℝ)) (hc x hx)),
      sum_const, nsmul_eq_mul] at h
    exact h
  rw [expect_eq_sum_div_card, hsum, hcard, expect_eq_sum_div_card, div_mul_eq_div_div, div_right_comm,
    sum_div]
  congr 1
  exact sum_congr rfl (fun x hx => by rw [expect_eq_sum_div_card, hc x hx])

set_option maxHeartbeats 800000 in
/-- The law of fixed overlapping slot sets under a uniform permutation:
first draw the marked labels, then complete the pool uniformly subject
to the prescribed occupancy. -/
theorem uniform_slot_design {n k j i : ℕ} (M P : Row n)
    (hM : M ∈ slice n (j+i)) (hP : P ∈ slice n k)
    (hoccupancy : (M ∩ P).card = i) (f : Row n × Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π • M, π • P)) =
      𝔼 S ∈ slice n (j+i), 𝔼 T ∈ (slice n k).filter (fun T => (S ∩ T).card = i), f (S,T) := by
  have hik : i ≤ k := by
    rw [← hoccupancy, ← (mem_powersetCard.mp hP).2]
    exact card_le_card inter_subset_right
  rw [uniform_permuted_occupancy_pair hM hP hoccupancy f]
  refine expect_uniform_fibres (slice n (j+i)) (slice n k)
    (fun S T => (S ∩ T).card = i) ((n-(j+i)).choose (k-i) * (j+i).choose i) ?_ f
  intro S hS
  have h := cellOccupancy_card (A := (univ : Row n)) (T := S) (subset_univ _) (k-i) i
  rw [Nat.sub_add_cancel hik, card_univ, Fintype.card_fin, (mem_powersetCard.mp hS).2] at h
  change (((univ : Row n).powersetCard k).filter (fun T => (S ∩ T).card = i)).card = _
  convert h using 2
  ext T
  simp only [mem_filter, inter_comm S T]

/-- Product weights on the marked positions of the uniform order have the
same weighted-pool marginal as choosing the marked set first. -/
theorem weighted_slot_design {n k j i : ℕ} (M P : Row n)
    (hM : M ∈ slice n (j+i)) (hP : P ∈ slice n k)
    (hoccupancy : (M ∩ P).card = i) (w : Fin n → ℝ) (f : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M, w x) * f (π • P)) /
      (𝔼 π : Equiv.Perm (Fin n), ∏ x ∈ π • M, w x) =
      wmean univ w (j+i)
        (fun S => 𝔼 T ∈ (slice n k).filter (fun T => (S ∩ T).card = i), f T) := by
  rw [uniform_slot_design M P hM hP hoccupancy (fun ST => (∏ x ∈ ST.1, w x)*f ST.2),
    uniform_permuted_row hM (fun S => ∏ x ∈ S, w x)]
  simp_rw [← mul_expect, expect_eq_sum_div_card]
  unfold wmean es slice
  by_cases hz : (((univ : Row n).powersetCard (j+i)).card : ℝ) = 0
  · have hm : ((univ : Row n).powersetCard (j+i)).Nonempty := ⟨M,hM⟩
    exact (hm.card_ne_zero (by exact_mod_cast hz)).elim
  · exact div_div_div_cancel_right₀ hz _ _


/-- The weighted order itself satisfies the likelihood correction for a
pool event. The slot overlap determines the two cell degrees without
conditioning on the labels revealed by the permutation. -/
theorem weighted_slot_event_bound {n k j i : ℕ} (M P : Row n)
    (hM : M ∈ slice n (j+i)) (hP : P ∈ slice n k)
    (hoccupancy : (M ∩ P).card = i) (w : Fin n → ℝ)
    (hw : ∀ x, 0 < w x) (E : Row n → Prop) [DecidablePred E]
    (V : ℝ)
    (hV : smean univ k (fun T =>
      (Real.exp (logCellLikelihood univ w j i T) /
        smean univ k (fun U => Real.exp (logCellLikelihood univ w j i U)) - 1)^2) ≤ V) :
    let p := smean univ k (fun T => if E T then 1 else 0)
    (𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M, w x) * (if E (π • P) then 1 else 0)) /
      (𝔼 π : Equiv.Perm (Fin n), ∏ x ∈ π • M, w x) ≤ p + Real.sqrt p * Real.sqrt V := by
  intro p
  have hk := card_le_card (mem_powersetCard.mp hP).1
  rw [(mem_powersetCard.mp hP).2] at hk
  have hi := card_le_card (show M ∩ P ⊆ P from inter_subset_right)
  rw [hoccupancy, (mem_powersetCard.mp hP).2] at hi
  have hj : j ≤ (univ : Row n).card-k := by
    have hcard : (M \ P).card = j := by
      rw [card_sdiff, inter_comm P M, hoccupancy, (mem_powersetCard.mp hM).2, Nat.add_sub_cancel]
    have hh := card_le_card (show M \ P ⊆ univ \ P from sdiff_subset_sdiff_left P (subset_univ _))
    rwa [hcard, card_sdiff_of_subset (subset_univ _), (mem_powersetCard.mp hP).2] at hh
  rw [weighted_slot_design M P hM hP hoccupancy w (fun T => if E T then 1 else 0)]
  exact weighted_pool_event_bound univ w k j i hk hj hi (fun x _ => hw x) E V hV

end WindowTree

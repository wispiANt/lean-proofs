module

public import LST.Cube

@[expose] public section

open Finset
namespace LST
variable {n t j : ℕ} {I : Point n}

@[simp] theorem mem_block {a : Point n} : a ∈ block t j I ↔ t+j ≤ (a ∩ I).card := by
  simp [block]

theorem block_cross (hI : I.card = t+2*j) : Cross t (block t j I) (block t j I) := by
  intro a ha b hb
  rw [mem_block] at ha hb
  have hu : (a ∩ I ∪ b ∩ I).card ≤ I.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have hi : ((a ∩ I) ∩ (b ∩ I)).card ≤ (a ∩ b).card :=
    card_le_card (inter_subset_inter inter_subset_left inter_subset_left)
  have := card_union_add_card_inter (a ∩ I) (b ∩ I)
  omega

theorem mass_block_reduce (p : ℝ) (s : Point n) :
    mass p (s ∪ I) (block t j I) = mass p I (block t j I) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [insert_union]
    by_cases e : i ∈ I
    · rwa [insert_eq_of_mem (mem_union_right _ e)]
    have he : on i (block t j I) = block t j I := by
      ext a
      have eq : insert i a ∩ I = a ∩ I := by
        ext k
        by_cases h : k = i
        · subst k; simp [e]
        · simp [h]
      rw [mem_on, mem_block, mem_block, eq]
    rw [mass_step (by simp [hi,e]), he, ih]
    ring

theorem block_measure (p : ℝ) (hI : I.card = t+2*j) :
    μ p (block t j I) = G p t j := by
  rw [← mass_univ, ← show (univ : Point n) ∪ I = univ by ext; simp, mass_block_reduce]
  unfold mass G H
  rw [← sum_filter]
  let F := I.powerset.filter (fun a => a ∈ block t j I)
  have fm (a : Point n) : a ∈ F ↔ a ⊆ I ∧ t+j ≤ a.card := by
    simp only [F, mem_filter, mem_powerset, mem_block]
    exact and_congr_right fun ha => by rw [inter_eq_left.mpr ha]
  have maps : ∀ a ∈ F, I.card - a.card ∈ range (j+1) := by
    intro a ha
    have := (fm a).mp ha
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hkI : k ≤ I.card := by omega
  have fiber : F.filter (fun a => I.card - a.card = k) = I.powersetCard (I.card-k) := by
    ext a
    rw [mem_filter, fm, mem_powersetCard]
    by_cases ha : a ⊆ I
    · have := card_le_card ha
      simp only [ha, true_and]
      omega
    · simp [ha]
  rw [fiber]
  calc
    _ = ∑ _a ∈ I.powersetCard (I.card-k), p^(I.card-k) * (1-p)^k := by
      refine sum_congr rfl fun a ha => ?_
      rw [(mem_powersetCard.mp ha).2, Nat.sub_sub_self hkI]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, Nat.choose_symm hkI, hI, mul_assoc]
end LST

module

public import GeneralPosition.Pairs

@[expose] public section

open Finset Classical
namespace Cascade.Binary
noncomputable section
variable {α β γ : Type} {I : Finset α} {T : Finset β}
  {s D : ℕ} {drop : α → Finset β}

-- Every input has s+1 marked drops. For each pair of positions
-- the missing anchor member distinguishes inputs sharing that pair.
structure Design (I : Finset α) (T : Finset β) (drop : α → Finset β) (s D : ℕ) : Prop where
  sub : ∀ i ∈ I, drop i ⊆ T
  size : ∀ i ∈ I, s+1 ≤ (drop i).card
  cap : s*T.card ≤ (s+1)*D
  pairs : ∀ a b : β, a ≠ b → (I.filter fun i => a ∈ drop i ∧ b ∈ drop i).card ≤ s+1

def hits (I : Finset α) (drop : α → Finset β) (A : Finset β) :=
  ∑ i ∈ I, (drop i ∩ A).card

theorem swap_count (I : Finset α) (T : Finset β) (p : α → β → Prop) [∀ i b, Decidable (p i b)] :
    ∑ i ∈ I, (T.filter (p i)).card = ∑ b ∈ T, (I.filter fun i => p i b).card := by
  have h (S : Finset α) (b : β) : (S.filter fun i => p i b).card = ∑ i ∈ S, if p i b then 1 else 0 := by rw [← sum_filter];simp
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp

theorem hits_swap (I : Finset α) (drop : α → Finset β) (A : Finset β) :
    hits I drop A = ∑ b ∈ A, (I.filter fun i => b ∈ drop i).card := by
  rw [← swap_count I A (fun i b => b ∈ drop i)]
  unfold hits
  apply sum_congr rfl
  intro i _
  congr 1
  ext
  simp [and_comm]

theorem Design.incidences (h : Design I T drop s D) (A : Finset β) {J : Finset α}
    (hj : J ⊆ I) :
    (hits J drop A - J.card)^2 ≤ J.card*((s+1)*A.card^2) := by
  let B := fun i => drop i ∩ A
  let w := fun i => (B i).card-1
  have hw : hits J drop A ≤ ∑ i ∈ J, (w i+1) :=
    sum_le_sum fun i _ => by unfold w B; omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hw
  have hcs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℕ)) w
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hcs
  apply (Nat.pow_le_pow_left (Nat.sub_le_iff_le_add.mpr hw) 2).trans
  apply hcs.trans
  apply Nat.mul_le_mul_left
  let p := fun i (z : β × β) => z.1 ∈ drop i ∧ z.2 ∈ drop i
  calc
    _ ≤ ∑ i ∈ J, (A.offDiag.filter (p i)).card := by
      apply sum_le_sum
      intro i _
      have he : A.offDiag.filter (p i) = (B i).offDiag := by
        ext z
        simp [p,B,mem_offDiag]
        tauto
      rw [he,offDiag_card,← Nat.mul_sub_one,sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ ∑ _ ∈ A.offDiag, (s+1) := by
      rw [swap_count J A.offDiag p]
      apply sum_le_sum
      intro z hz
      exact (card_le_card (filter_subset_filter (p := fun i => p i z) hj)).trans
        (h.pairs _ _ (mem_offDiag.mp hz).2.2)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm,offDiag_card,sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem Design.many (h : Design I T drop s D) (A : Finset β)
    (hh : (s+1)*I.card ≤ 4*(hits I drop A-I.card)) :
    (s+1)*I.card ≤ 16*A.card^2 := by
  by_cases hn : I.card = 0
  · simp [hn]
  have hp : 0 < (s+1)*I.card := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  have he := Nat.pow_le_pow_left hh 2
  rw [mul_pow 4] at he
  linarith only [he,h.incidences A Subset.rfl]

end
end Cascade.Binary

module

public import GeneralPosition.Repeats

@[expose] public section

open Finset Classical
namespace Cascade.Binary
noncomputable section
variable {α β γ : Type} {I : Finset α} {T : Finset β}
  {s D L R : ℕ} {drop : α → Finset β}

theorem cover_hits {A : Finset β} (obj : α → Finset γ) (bad : β → Finset γ)
    (hh : ∀ i ∈ I, ∀ b ∈ drop i, b ∈ A → ∃ v ∈ obj i, v ∈ bad b)
    {V : Finset γ} (hv : ∀ i ∈ I, obj i ⊆ V) :
    hits I drop A ≤ ∑ v ∈ V,
      hits (I.filter fun i => v ∈ obj i) drop (A.filter fun b => v ∈ bad b) := by
  unfold hits
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  let F := fun v => if v ∈ obj i then drop i ∩ A.filter (fun b => v ∈ bad b) else ∅
  have hsub : drop i ∩ A ⊆ V.biUnion F := by
    intro b hb
    obtain ⟨hl,hr⟩ := mem_inter.mp hb
    obtain ⟨v,ho,hb⟩ := hh i hi b hl hr
    exact mem_biUnion.mpr ⟨v,hv i hi ho,by simpa [F,ho] using
      (mem_inter.mpr ⟨hl,mem_filter.mpr ⟨hr,hb⟩⟩ :
        b ∈ drop i ∩ A.filter (fun b => v ∈ bad b))⟩
  apply (card_le_card hsub).trans
  apply (card_biUnion_le).trans
  apply sum_le_sum
  intro v _
  by_cases h : v ∈ obj i <;> simp [F,h]

theorem Design.object_bound (h : Design I T drop s D) {J : Finset α} (hj : J ⊆ I)
    (A : Finset β) (hl : J.card ≤ 9*L)
    (he : (8*R)^2*(9*L) ≤ (s+1)*I.card^2) :
    8*R*(hits J drop A-J.card) ≤ (s+1)*I.card*A.card := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (h.incidences A hj)).trans
  have ht := (Nat.mul_le_mul_left _ hl).trans he
  exact (show _ = (8*R)^2*J.card*((s+1)*A.card^2) by ring).trans_le
    ((Nat.mul_le_mul_right _ ht).trans_eq (by ring))

theorem Design.robust (h : Design I T drop s D) (hs : 7 ≤ s) (hR : 0 < R)
    (he : (8*R)^2*(9*L) ≤ (s+1)*I.card^2)
    (G : Finset β) (obj : α → Finset γ) (bad : β → Finset γ)
    (hh : ∀ i ∈ I, ∀ b ∈ drop i, b ∈ T \ G → ∃ v ∈ obj i, v ∈ bad b)
    (hobj : ∀ i ∈ I, (obj i).card ≤ 3)
    (hl : ∀ v, (I.filter fun i => v ∈ obj i).card ≤ 9*L)
    (hb : ∑ b ∈ T \ G, (bad b).card ≤ R) :
    (s+1)*I.card ≤ 16*G.card^2 := by
  let V := I.biUnion obj
  let J := fun v => I.filter fun i => v ∈ obj i
  let A := fun v => (T \ G).filter fun b => v ∈ bad b
  have hv (i) (hi : i ∈ I) : obj i ⊆ V := subset_biUnion_of_mem obj hi
  have ho : ∑ v ∈ V, (J v).card ≤ 3*I.card := by
    unfold J
    rw [swap_count V I (fun v i => v ∈ obj i),mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (card_le_card (show V.filter (· ∈ obj i) ⊆ obj i from
      fun _ h => (mem_filter.mp h).2)).trans (hobj i hi)
  have ha : ∑ v ∈ V, (A v).card ≤ R := by
    unfold A
    rw [swap_count V (T \ G) (fun v b => v ∈ bad b)]
    exact (sum_le_sum fun b _ => card_le_card
      (show V.filter (· ∈ bad b) ⊆ bad b from fun _ h => (mem_filter.mp h).2)).trans hb
  have hw : 8*R*hits I drop (T \ G) ≤ 8*R*(3*I.card)+(s+1)*I.card*R := by
    apply (Nat.mul_le_mul_left _ (cover_hits obj bad hh hv)).trans
    apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left _ ho) (Nat.mul_le_mul_left _ ha))
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have ht := h.object_bound (filter_subset (fun i => v ∈ obj i) I) (A v) (hl v) he
    change 8*R*(hits (J v) drop (A v)-(J v).card) ≤ _ at ht
    rw [Nat.mul_sub] at ht
    exact (Nat.sub_le_iff_le_add.mp ht).trans_eq (Nat.add_comm _ _)
  have hd : 8*hits I drop (T \ G) ≤ 24*I.card+(s+1)*I.card := by
    apply Nat.le_of_mul_le_mul_left _ hR
    linarith only [hw]
  apply h.many
  have hl : (s+1)*I.card+4*I.card ≤ 4*hits I drop G := by
    linarith only [h.split G,hd,Nat.mul_le_mul_right I.card hs]
  omega

end
end Cascade.Binary

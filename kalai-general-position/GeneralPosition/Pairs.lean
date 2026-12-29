module

public import GeneralPosition.Ties

@[expose] public section

open Finset
namespace Cascade
noncomputable section
variable {α β ι : Type} [DecidableEq α] [DecidableEq β] (p : α → β)
  {S T : Finset α}

def excess (T : Finset α) := T.card - (T.image p).card
def fibre (T : Finset α) (b : β) := T.filter fun i => p i = b
def pairs (T : Finset α) := T.offDiag.filter fun z => p z.1 = p z.2

theorem excess_mono (h : T ⊆ S) : excess p T ≤ excess p S := by
  have he := card_union_le ((S \ T).image p) (T.image p)
  rw [← image_union,sdiff_union_of_subset h] at he
  have hl := card_image_le (s := S \ T) (f := p)
  rw [card_sdiff_of_subset h] at hl
  have := card_le_card h
  unfold excess
  omega

omit [DecidableEq α] in
theorem excess_sum (T : Finset α) :
    ∑ b ∈ T.image p, ((fibre p T b).card - 1) = excess p T := by
  have he : ∑ b ∈ T.image p, (fibre p T b).card = T.card := by
    simpa [fibre] using sum_fiberwise_of_maps_to (s := T) (t := T.image p) (g := p)
      (fun i hi => mem_image_of_mem _ hi) (fun _ => 1 : α → ℕ)
  rw [sum_tsub_distrib _ (f := fun b => (fibre p T b).card) (g := fun _ => 1) ?_,he]
  · simp [excess]
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

theorem pairs_bound (T : Finset α) :
    (pairs p T).card ≤ excess p T * (excess p T + 1) := by
  let P := fun b => (fibre p T b).offDiag
  have hsub : pairs p T ⊆ (T.image p).biUnion P := by
    intro z hz
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp ha
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem p hi,mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hi,rfl⟩,mem_filter.mpr ⟨hj,he.symm⟩,hne⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  rw [← excess_sum p T]
  rw [sum_mul]
  apply sum_le_sum
  intro b hb
  have hl := single_le_sum (f := fun b => (fibre p T b).card - 1)
    (fun _ _ => Nat.zero_le _) hb
  rw [offDiag_card,← Nat.sub_one_mul]
  exact Nat.mul_le_mul_left _ (by omega)

theorem pair_charges (T : Finset α) (I : Finset ι) (D : ι → Finset α) (k : ℕ)
    (hs : ∀ i ∈ I, D i ⊆ T) (hk : ∀ i ∈ I, k ≤ (D i).card)
    (ht : ∀ i ∈ I, ∀ x ∈ D i, ∀ y ∈ D i, p x = p y)
    (hu : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ D i, ∀ y ∈ D i,
      x ≠ y → x ∈ D j → y ∈ D j → i = j) :
    k * (k-1) * I.card ≤ min (T.card * (T.card-1)) (excess p T * (excess p T+1)) := by
  classical
  let P := fun i => (D i).offDiag
  have hd : (I : Set ι).PairwiseDisjoint P := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hzi
    obtain ⟨hx',hy',_⟩ := mem_offDiag.mp hzj
    exact hne (hu i hi j hj _ hx _ hy hxy hx' hy')
  have hl : k * (k-1) * I.card ≤ (pairs p T).card := by
    have hsub : I.biUnion P ⊆ pairs p T := by
      intro z hz
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hz
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs i hi hx,hs i hi hy,hne⟩,ht i hi _ hx _ hy⟩
    apply le_trans _ (card_le_card hsub)
    rw [card_biUnion hd,mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [offDiag_card,← Nat.mul_sub_one]
    exact Nat.mul_le_mul (hk i hi) (Nat.sub_le_sub_right (hk i hi) _)
  refine le_min (hl.trans ?_) (hl.trans (pairs_bound p T))
  rw [Nat.mul_sub_one,← offDiag_card]
  exact card_filter_le _ _

omit [DecidableEq α] in
theorem large_classes (T : Finset α) (c : ℕ)
    (h : ∀ x ∈ T, ∃ A ⊆ T, c+1 ≤ A.card ∧ ∀ y ∈ A, p y = p x) :
    c * T.card ≤ (c+1) * excess p T := by
  have hl : (c+1) * (T.image p).card ≤ T.card := by
    have he : ∑ b ∈ T.image p, (fibre p T b).card = T.card := by
      simpa [fibre] using sum_fiberwise_of_maps_to (s := T) (t := T.image p) (g := p)
        (fun i hi => mem_image_of_mem _ hi) (fun _ => 1 : α → ℕ)
    rw [mul_comm,← smul_eq_mul,← sum_const,← he]
    apply sum_le_sum
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨A,ha,hc,hp⟩ := h x hx
    exact hc.trans (card_le_card fun y hy => mem_filter.mpr ⟨ha hy,hp y hy⟩)
  rw [excess,Nat.mul_sub,add_mul,one_mul]
  omega

end
end Cascade

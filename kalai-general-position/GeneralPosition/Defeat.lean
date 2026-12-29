module

public import GeneralPosition.Hitting

@[expose] public section

open Finset Classical
namespace Cascade.Binary
variable {α β γ : Type} {I : Finset α} {T : Finset β}
  {s D L R B : ℕ} {drop : α → Finset β}

theorem defeat (I : Finset α) (obj : α → Finset γ) (banned : Finset γ)
    (hne : ∀ i ∈ I, (obj i).Nonempty)
    (hsize : ∀ i ∈ I, (obj i).card ≤ 3)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (obj i) banned → Disjoint (obj j) banned →
      Disjoint (obj i) (obj j) → False) :
    ∃ F : Finset γ, F.card ≤ banned.card+3 ∧ ∀ i ∈ I, ∃ v ∈ obj i, v ∈ F := by
  by_cases he : ∃ i ∈ I, Disjoint (obj i) banned ∧ (obj i).Nonempty
  · obtain ⟨i,hi,hd,hn⟩ := he
    refine ⟨banned ∪ obj i,(card_union_le _ _).trans (Nat.add_le_add_left (hsize i hi) _),?_⟩
    intro j hj
    by_contra! hbad
    have h1 : Disjoint (obj j) banned :=
      disjoint_left.mpr fun v hv hb => hbad v hv (mem_union_left _ hb)
    have h2 : Disjoint (obj j) (obj i) :=
      disjoint_left.mpr fun v hv hb => hbad v hv (mem_union_right _ hb)
    apply h j hj i hi _ h1 hd h2
    rintro rfl
    obtain ⟨v,hv⟩ := hn
    exact disjoint_left.mp h2 hv hv
  refine ⟨banned,by omega,?_⟩
  intro i hi
  exact not_disjoint_iff.mp fun hd => he ⟨i,hi,hd,hne i hi⟩

theorem Design.survive (h : Design I T drop s D) (hs : 7 ≤ s)
    (hD : 0 < D) {q : ℕ} (he : (8*(5*D*2^q))^2*(9*L) ≤ (s+1)*I.card^2)
    (G : Finset β) (obj : α → Finset γ)
    (hne : ∀ i ∈ I, (obj i).Nonempty) (hobj : ∀ i ∈ I, (obj i).card ≤ 3)
    (hl : ∀ v, (I.filter fun i => v ∈ obj i).card ≤ 9*L)
    (hh : ∀ b ∈ T \ G, ∃ F : Finset γ, F.card+3 ≤ 4*2^q ∧
      ∀ i ∈ I, b ∈ drop i → ∀ j ∈ I, b ∈ drop j → i ≠ j →
        Disjoint (obj i) F → Disjoint (obj j) F → Disjoint (obj i) (obj j) → False) :
    (s+1)*I.card ≤ 16*G.card^2 := by
  have hbad (b) (hb : b ∈ T \ G) :
      ∃ F : Finset γ, F.card ≤ 4*2^q ∧
        ∀ i ∈ I, b ∈ drop i → ∃ v ∈ obj i, v ∈ F := by
    obtain ⟨F,hf,hblock⟩ := hh b hb
    obtain ⟨A,hA,ha⟩ := defeat (I.filter fun i => b ∈ drop i) obj F
      (fun i hi => hne i (mem_filter.mp hi).1) (fun i hi => hobj i (mem_filter.mp hi).1)
      (fun i hi j hj => hblock i (mem_filter.mp hi).1 (mem_filter.mp hi).2 j
        (mem_filter.mp hj).1 (mem_filter.mp hj).2)
    exact ⟨A,hA.trans hf,fun i hi he => ha i (mem_filter.mpr ⟨hi,he⟩)⟩
  choose! bad hsize hhit using hbad
  apply h.robust hs (by positivity) he G obj bad (fun i hi b hb hg => hhit b hg i hi hb)
    hobj hl
  apply (sum_le_sum hsize).trans
  rw [sum_const,smul_eq_mul]
  have ht : 4*T.card ≤ 5*D := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s)
    linarith only [h.cap,Nat.mul_le_mul_right D hs,Nat.zero_le D]
  linarith only [Nat.mul_le_mul_right (2^q)
    ((Nat.mul_le_mul_left 4 (card_le_card (sdiff_subset (s := T) (t := G)))).trans ht)]

end Cascade.Binary

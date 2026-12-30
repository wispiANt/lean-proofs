module
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

@[expose] public noncomputable section
namespace Shore
open Finset
variable {α β : Type*}

def mean (s : Finset α) (f : α → ℚ) := (∑ x ∈ s, f x) / s.card

lemma mean_map [DecidableEq β] (s : Finset α) (t : Finset β) (g : α → β)
    (m : ℕ) (hm : 0 < m) (_ht : t.Nonempty)
    (maps : ∀ x ∈ s, g x ∈ t)
    (fib : ∀ y ∈ t, (s.filter fun x => g x = y).card = m) (f : β → ℚ) :
    mean s (fun x => f (g x)) = mean t f := by
  have total (u : β → ℚ) : ∑ x ∈ s, u (g x) = (m : ℚ) * ∑ y ∈ t, u y := by
    rw [← sum_fiberwise_of_maps_to' maps u, mul_sum]
    exact sum_congr rfl fun y hy => by rw [sum_const,nsmul_eq_mul,fib y hy]
  have hcard : (s.card : ℚ) = m * (t.card : ℚ) := by
    simpa using total (fun _ => 1)
  unfold mean
  rw [total,hcard,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')]

variable [DecidableEq α] {p q : ℕ} {s : Finset α}

def cuts (s : Finset α) (p q : ℕ) :=
  ((s.powersetCard p) ×ˢ (s.powersetCard q)).filter fun a => Disjoint a.1 a.2

lemma mem_cuts {a : Finset α × Finset α} :
    a ∈ cuts s p q ↔ (a.1 ⊆ s ∧ a.1.card = p) ∧
      (a.2 ⊆ s ∧ a.2.card = q) ∧ Disjoint a.1 a.2 := by
  simp only [cuts,mem_filter,mem_product,mem_powersetCard,and_assoc]

lemma cut_left (h : p+q ≤ s.card) (f : Finset α → ℚ) :
    mean (cuts s p q) (fun a => f a.1) = mean (s.powersetCard p) f := by
  apply mean_map _ _ Prod.fst ((s.card-p).choose q) (Nat.choose_pos (by omega))
    (card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos (by omega)))
    (fun a ha => mem_powersetCard.mpr (mem_cuts.mp ha).1)
  intro I hI
  obtain ⟨hi,ei⟩ := mem_powersetCard.mp hI
  rw [← ei,← card_sdiff_of_subset hi,← card_powersetCard]
  refine card_bij' (fun a _ => a.2) (fun J _ => (I,J)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨J,L⟩ ha
    obtain ⟨ha,rfl⟩ := mem_filter.mp ha
    obtain ⟨_,⟨hs,he⟩,hd⟩ := mem_cuts.mp ha
    exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨hs hx,fun hh => disjoint_left.mp hd hh hx⟩,he⟩
  · intro J hJ
    obtain ⟨hj,ej⟩ := mem_powersetCard.mp hJ
    exact mem_filter.mpr ⟨mem_cuts.mpr ⟨⟨hi,rfl⟩,⟨hj.trans sdiff_subset,ej⟩,
      disjoint_sdiff.mono_right hj⟩,rfl⟩
  · intro a ha
    exact Prod.ext (mem_filter.mp ha).2.symm rfl

lemma cut_union (h : p+q ≤ s.card) (f : Finset α → ℚ) :
    mean (cuts s p q) (fun a => f (a.1 ∪ a.2)) = mean (s.powersetCard (p+q)) f := by
  apply mean_map (cuts s p q) (s.powersetCard (p+q)) (fun a => a.1 ∪ a.2) ((p+q).choose p)
    (Nat.choose_pos (by omega)) (card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos h))
  · intro a ha
    obtain ⟨⟨hi,ei⟩,⟨hj,ej⟩,hd⟩ := mem_cuts.mp ha
    exact mem_powersetCard.mpr ⟨union_subset hi hj,by rw [card_union_of_disjoint hd,ei,ej]⟩
  intro U hU
  obtain ⟨hu,eu⟩ := mem_powersetCard.mp hU
  rw [← eu, ← card_powersetCard]
  refine card_bij' (fun a _ => a.1) (fun I _ => (I,U \ I)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hc,he⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨he ▸ subset_union_left,(mem_cuts.mp hc).1.2⟩
  · intro I hI
    obtain ⟨hi,ei⟩ := mem_powersetCard.mp hI
    exact mem_filter.mpr ⟨mem_cuts.mpr ⟨⟨hi.trans hu,ei⟩,⟨sdiff_subset.trans hu,by
      rw [card_sdiff_of_subset hi,eu,ei,Nat.add_sub_cancel_left]⟩,disjoint_sdiff⟩,
      union_sdiff_of_subset hi⟩
  · intro a ha
    obtain ⟨hc,he⟩ := mem_filter.mp ha
    exact Prod.ext rfl (he ▸ union_sdiff_cancel_left (mem_cuts.mp hc).2.2)

lemma cut_right (h : p+q ≤ s.card) (f : Finset α → ℚ) :
    mean (cuts s p q) (fun a => f a.2) = mean (s.powersetCard q) f := by
  rw [← cut_left (q := p) (p := q) (s := s) (by omega)]
  have eq (g : Finset α → ℚ) : ∑ a ∈ cuts s p q, g a.2 = ∑ a ∈ cuts s q p, g a.1 := by
    refine sum_bij' (fun a _ => a.swap) (fun a _ => a.swap) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨u,v,d⟩ := mem_cuts.mp ha
      exact mem_cuts.mpr ⟨v,u,d.symm⟩
    · intro a ha
      obtain ⟨u,v,d⟩ := mem_cuts.mp ha
      exact mem_cuts.mpr ⟨v,u,d.symm⟩
    all_goals intros; rfl
  have ec : ((cuts s p q).card : ℚ) = (cuts s q p).card := by
    simpa using eq (fun _ => 1)
  unfold mean
  rw [ec,eq]

theorem split_indices (h : p+q ≤ s.card) (f g u : Finset α → ℚ)
    (step : ∀ I ∈ s.powersetCard p, ∀ J ∈ s.powersetCard q,
      Disjoint I J → u (I ∪ J) ≤ f I + g J) :
    mean (s.powersetCard (p+q)) u ≤ mean (s.powersetCard p) f + mean (s.powersetCard q) g := by
  rw [← cut_union h,← cut_left h,← cut_right h]
  unfold mean
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hi,hj,hd⟩ := mem_cuts.mp ha
  exact step _ (mem_powersetCard.mpr hi) _ (mem_powersetCard.mpr hj) hd

end Shore

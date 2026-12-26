module

public import CancellativeFive.Eventual

@[expose] public section

/-! Strict integer weight bound at support sizes six and seven. -/

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]


private theorem single_strict (ht : 6 ≤ Fintype.card V) (a : V → ℕ) (ha : ∀ i, 0 < a i)
    (E : Finset V) (he : E.card = 5) : ∏ i ∈ E, a i < P (∑ i, a i) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < E.card by omega)
  let m := ∑ i ∈ univ \ E, a i
  have hm : 0 < m := by
    apply sum_pos (fun i _ => ha i)
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, he]
    omega
  let b := Function.update a x (m + a x)
  have hs : ∑ i ∈ E, b i = ∑ i, a i := by
    rw [← sum_sdiff (f := a) (subset_univ E), ← add_sum_erase E b hx,
      ← add_sum_erase E a hx, ← add_assoc]
    congr 1
    · exact Function.update_self _ _ _
    · exact sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _
  refine lt_of_lt_of_le ?_ (hs ▸ prod5_le E he _ b rfl : ∏ i ∈ E, b i ≤ P (∑ i, a i))
  rw [← mul_prod_erase E b hx, ← mul_prod_erase E a hx]
  have hp : ∏ i ∈ E.erase x, b i = ∏ i ∈ E.erase x, a i :=
    prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _
  rw [hp, show b x = m + a x from Function.update_self _ _ _]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (prod_pos fun i _ => ha i)

private theorem double_strict (a : V → ℕ) (ha : ∀ i, 0 < a i)
    (E F : Finset V) (he : E.card = 5) (hf : F.card = 5)
    (hi : (E ∩ F).card = 3) (hu : E ∪ F = univ) :
    (∏ i ∈ E, a i) + (∏ i ∈ F, a i) < P (∑ i, a i) := by
  let I := E ∩ F
  have he' : I ⊆ E := inter_subset_left
  have hf' : I ⊆ F := inter_subset_right
  obtain ⟨x,y,hxy,hp⟩ := card_eq_two.mp
    (show (E \ I).card = 2 by rw [card_sdiff_of_subset he', he, show I.card = 3 from hi])
  obtain ⟨u,v,huv,hq⟩ := card_eq_two.mp
    (show (F \ I).card = 2 by rw [card_sdiff_of_subset hf', hf, show I.card = 3 from hi])
  have hcomp : univ \ E = F \ I := by
    rw [← hu]
    ext i
    simp only [I, mem_sdiff, mem_union, mem_inter]
    tauto
  let b := fun i => if i = x then a x + a u else if i = y then a y + a v else a i
  have hb (i : V) (hi : i ∈ I) : b i = a i := by
    have hni : i ∉ ({x,y} : Finset V) := by
      rw [← hp]
      exact fun h => (mem_sdiff.mp h).2 hi
    simp only [mem_insert, mem_singleton, not_or] at hni
    simp [b, hni]
  have bx : b x = a x + a u := by simp [b]
  have by' : b y = a y + a v := by simp [b, Ne.symm hxy]
  have hs : ∑ i ∈ E, b i = ∑ i, a i := by
    rw [← sum_sdiff (f := a) (subset_univ E), hcomp, hq, sum_pair huv,
      ← sum_sdiff (f := a) he', ← sum_sdiff (f := b) he', hp, sum_pair hxy,
      sum_pair hxy, bx, by', sum_congr (s₂ := I) rfl hb]
    ring
  have hle := prod5_le E he _ b rfl
  rw [hs] at hle
  refine lt_of_lt_of_le ?_ hle
  rw [← prod_sdiff (f := a) he', ← prod_sdiff (f := a) hf', ← prod_sdiff (f := b) he',
    hp, hq, prod_pair hxy, prod_pair huv, prod_pair hxy, bx, by',
    prod_congr (s₂ := I) rfl hb, ← add_mul]
  apply Nat.mul_lt_mul_of_pos_right _ (prod_pos fun i _ => ha i)
  nlinarith [Nat.mul_pos (ha x) (ha v), Nat.mul_pos (ha u) (ha y)]

/-- Two distinct edges cover all vertices, so cancellation excludes a third. -/
theorem six_seven_strict {H : Finset (Finset V)} (hc : Canc H)
    (hu : U4 H)
    (ht : 6 ≤ Fintype.card V) (ht' : Fintype.card V ≤ 7)
    (a : V → ℕ) (ha : ∀ i, 0 < a i) :
    (∑ E ∈ H, ∏ i ∈ E, a i) < P (∑ i, a i) := by
  by_cases h0 : H = ∅
  · rw [h0, sum_empty]
    have hn : Fintype.card V ≤ ∑ i, a i := by
      simpa using sum_le_sum (s := (univ : Finset V)) (f := fun _ => 1) (g := a)
        (fun i _ => ha i)
    unfold P
    apply prod_pos
    intro i _
    omega
  obtain ⟨E, hE⟩ := nonempty_iff_ne_empty.mpr h0
  by_cases h1 : H.card ≤ 1
  · have hh : H = {E} := eq_singleton_iff_unique_mem.mpr
      ⟨hE, fun F hF => card_le_one.mp h1 F hF E hE⟩
    rw [hh, sum_singleton]
    exact single_strict ht a ha E (hc.1 E hE)
  have hpair (F : Finset V) (hF : F ∈ H) (hne : F ≠ E) :
      (E ∩ F).card = 3 ∧ E ∪ F = univ := by
    have hlt : (E ∩ F).card < 4 := lt_of_not_ge fun h => hne (hu E hE F hF h).symm
    have hsum := card_union_add_card_inter E F
    rw [hc.1 E hE, hc.1 F hF] at hsum
    have hle := card_le_univ (E ∪ F)
    exact ⟨by omega, eq_univ_of_card _ (by omega)⟩
  obtain ⟨F, hF, hne⟩ := exists_mem_ne (lt_of_not_ge h1) E
  obtain ⟨hi, hU⟩ := hpair F hF hne
  have hh : H = {E,F} := by
    ext G
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hG
      by_cases he : G = E
      · exact Or.inl he
      exact Or.inr (hc.2 E hE G hG F hF ((hpair G hG he).2.trans hU.symm))
    · rintro (rfl | rfl) <;> assumption
  rw [hh, sum_pair hne.symm]
  exact double_strict a ha E F (hc.1 E hE) (hc.1 F hF) hi hU

end CancellativeFive.Weighted

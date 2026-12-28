module

public import FixedProof.Scores.CompB

@[expose] public section

/-!
# Exchangeable positions

For Lemma 45, steps (1) and (2). `P`, `P'` are the positions of a row. `dE H P P' a b` is the change of `H` if the label at the position `a` leaves the row
and the label at the position `b` outside enters it. If a function does not change under exchanges of positions in `A` and in `B`, then it sees only the mean of
`dE` over `A × B`, and this mean is almost the full drift.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α}

theorem im_act (w : Od U) (g : Equiv.Perm (Fin U.card)) (P : Finset (Fin U.card)) : Od.im (g.trans w : Od U) P = w.im (P.image g) := by
  unfold Od.im; rw [image_image]; rfl

theorem E2_act (g : Equiv.Perm (Fin U.card)) (g' : Equiv.Perm (Fin V.card)) (F : Od U → Od V → ℝ) :
    E2 U V (fun w w' => F (g.trans w) (g'.trans w')) = E2 U V F := by
  unfold E2
  have e1 : ∀ w : Od U, 𝔼 w' : Od V, F w (g'.trans w') = 𝔼 w' : Od V, F w w' := fun w =>
    Fintype.expect_equiv (Equiv.equivCongr g'.symm (Equiv.refl _)) _ _ fun w' => by congr 1
  simp only [e1]
  exact Fintype.expect_equiv (Equiv.equivCongr g.symm (Equiv.refl _)) (fun w => 𝔼 w' : Od V, F (g.trans w) w') _ fun w => by congr 1

noncomputable def dE (H : Finset α → Finset α → ℝ) (P : Finset (Fin U.card)) (P' : Finset (Fin V.card)) (a : Fin U.card) (b : Fin V.card) (w : Od U) (w' : Od V) : ℝ :=
  H (w.im P) (w'.im P') - H (w.im (P.erase a)) (w'.im (insert b P'))

variable {H : Finset α → Finset α → ℝ} {P : Finset (Fin U.card)} {P' : Finset (Fin V.card)}

theorem dE_act {g : Equiv.Perm (Fin U.card)} {g' : Equiv.Perm (Fin V.card)} (hg : P.image g = P) (hg' : P'.image g' = P') (a : Fin U.card) (b : Fin V.card)
    (w : Od U) (w' : Od V) : dE H P P' a b (g.trans w) (g'.trans w') = dE H P P' (g a) (g' b) w w' := by
  unfold dE
  rw [im_act, im_act, im_act, im_act, image_erase g.injective, image_insert, hg, hg']

theorem swap_image {ι : Type*} [DecidableEq ι] {S : Finset ι} {a b : ι} (h : a ∈ S ↔ b ∈ S) : S.image (Equiv.swap a b) = S := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact h.1 hy
    · subst h2; exact h.2 hy
    · exact hy
  · rw [card_image_of_injective _ (Equiv.injective _)]

/-- two different elements can be moved to two others inside `S` -/
theorem two_move {ι : Type*} [DecidableEq ι] (S : Finset ι) {a c a' c' : ι} (h1 : a ∈ S ↔ a' ∈ S) (h2 : c ∈ S ↔ c' ∈ S) (h3 : a ∈ S ↔ c ∈ S) (n1 : a ≠ c) (n2 : a' ≠ c') :
    ∃ g : Equiv.Perm ι, S.image g = S ∧ g a = a' ∧ g c = c' := by
  set c₁ := Equiv.swap a a' c with hc
  have k1 : c₁ ≠ a' := by
    rw [hc]; intro h
    have := (Equiv.swap a a').injective (h.trans (Equiv.swap_apply_left a a').symm)
    exact n1 this.symm
  have k2 : c₁ ∈ S ↔ c' ∈ S := by
    rw [hc, Equiv.swap_apply_def]
    split_ifs with e1 e2
    · exact absurd e1.symm n1
    · rw [h3, h2]
    · exact h2
  refine ⟨(Equiv.swap a a').trans (Equiv.swap c₁ c'), ?_, ?_, ?_⟩
  · rw [Equiv.coe_trans, ← image_image, swap_image h1, swap_image k2]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne k1.symm n2]
  · rw [Equiv.trans_apply, ← hc, Equiv.swap_apply_left]

/-- one common value for all pairs with different positions -/
theorem dE_two {a c a' c' : Fin U.card} {b d b' d' : Fin V.card} (ha : a ∈ P) (hc : c ∈ P) (ha' : a' ∈ P) (hc' : c' ∈ P) (hb : b ∉ P') (hd : d ∉ P') (hb' : b' ∉ P')
    (hd' : d' ∉ P') (n1 : a ≠ c) (n2 : a' ≠ c') (n3 : b ≠ d) (n4 : b' ≠ d') :
    E2 U V (fun w w' => dE H P P' a b w w' * dE H P P' c d w w') = E2 U V fun w w' => dE H P P' a' b' w w' * dE H P P' c' d' w w' := by
  obtain ⟨g, g1, g2, g3⟩ := two_move P (iff_of_true ha ha') (iff_of_true hc hc') (iff_of_true ha hc) n1 n2
  obtain ⟨g', g1', g2', g3'⟩ := two_move P' (iff_of_false hb hb') (iff_of_false hd hd') (iff_of_false hb hd) n3 n4
  rw [← E2_act g g']
  congr 1; funext w w'
  rw [dE_act g1 g1', dE_act g1 g1', g2, g3, g2', g3']

theorem dE_one {a a' : Fin U.card} {b b' : Fin V.card} (ha : a ∈ P) (ha' : a' ∈ P) (hb : b ∉ P') (hb' : b' ∉ P') (φ : Finset α → Finset α → ℝ) (k : ℝ → ℝ) :
    E2 U V (fun w w' => φ (w.im P) (w'.im P') * k (dE H P P' a b w w')) = E2 U V fun w w' => φ (w.im P) (w'.im P') * k (dE H P P' a' b' w w') := by
  have g1 : P.image (Equiv.swap a a') = P := swap_image (iff_of_true ha ha')
  have g1' : P'.image (Equiv.swap b b') = P' := swap_image (iff_of_false hb hb')
  rw [← E2_act (Equiv.swap a a') (Equiv.swap b b')]
  congr 1; funext w w'
  rw [dE_act g1 g1', im_act, im_act, g1, g1', Equiv.swap_apply_left, Equiv.swap_apply_left]

/-- the square of a sum over `A × B`, expanded -/
theorem sq_expand {A : Finset (Fin U.card)} {B : Finset (Fin V.card)} (hA : A ⊆ P) (hB : ∀ b ∈ B, b ∉ P') {s c : ℝ} (hs : 0 ≤ s)
    (h2 : ∀ a ∈ P, ∀ b ∉ P', E2 U V (fun w w' => dE H P P' a b w w' ^ 2) ≤ s)
    (hc : ∀ a ∈ P, ∀ a' ∈ P, ∀ b ∉ P', ∀ b' ∉ P', a ≠ a' → b ≠ b' → E2 U V (fun w w' => dE H P P' a b w w' * dE H P P' a' b' w w') = c) :
    |E2 U V (fun w w' => (∑ p ∈ A ×ˢ B, dE H P P' p.1 p.2 w w') ^ 2) - (A.card * (A.card - 1) : ℝ) * (B.card * (B.card - 1)) * c| ≤
      (A.card * B.card : ℝ) * (A.card + B.card) * s := by
  have cs : ∀ p ∈ A ×ˢ B, ∀ q ∈ A ×ˢ B, |E2 U V (fun w w' => dE H P P' p.1 p.2 w w' * dE H P P' q.1 q.2 w w')| ≤ s := by
    intro p hp q hq
    obtain ⟨p1, p2⟩ := mem_product.1 hp
    obtain ⟨q1, q2⟩ := mem_product.1 hq
    refine (n2_cs _ _).trans ?_
    have h1 : n2 U V (dE H P P' p.1 p.2) ≤ √s := Real.sqrt_le_sqrt (h2 _ (hA p1) _ (hB _ p2))
    have h3 : n2 U V (dE H P P' q.1 q.2) ≤ √s := Real.sqrt_le_sqrt (h2 _ (hA q1) _ (hB _ q2))
    calc _ ≤ √s * √s := mul_le_mul h1 h3 (n2_nonneg _) (Real.sqrt_nonneg _)
      _ = s := Real.mul_self_sqrt hs
  have e1 : E2 U V (fun w w' => (∑ p ∈ A ×ˢ B, dE H P P' p.1 p.2 w w') ^ 2) =
      ∑ p ∈ A ×ˢ B, ∑ q ∈ A ×ˢ B, E2 U V (fun w w' => dE H P P' p.1 p.2 w w' * dE H P P' q.1 q.2 w w') := by
    simp only [← E2_sum]; congr 1; funext w w'; rw [sq, sum_mul_sum]
  have e2 : (A.card * (A.card - 1) : ℝ) * (B.card * (B.card - 1)) * c = ∑ p ∈ A ×ˢ B, ∑ q ∈ (A ×ˢ B).filter fun q => p.1 ≠ q.1 ∧ p.2 ≠ q.2, c := by
    have : ∀ p ∈ A ×ˢ B, ∑ q ∈ (A ×ˢ B).filter (fun q => p.1 ≠ q.1 ∧ p.2 ≠ q.2), c = ((A.card : ℝ) - 1) * (B.card - 1) * c := by
      intro p hp
      obtain ⟨p1, p2⟩ := mem_product.1 hp
      have : (A ×ˢ B).filter (fun q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) = A.erase p.1 ×ˢ B.erase p.2 := by
        ext q; simp only [mem_filter, mem_product, mem_erase]; tauto
      rw [this, sum_const, card_product, card_erase_of_mem p1, card_erase_of_mem p2, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub (card_pos.2 ⟨_, p1⟩),
        Nat.cast_sub (card_pos.2 ⟨_, p2⟩), Nat.cast_one]
    rw [sum_congr rfl this, sum_const, card_product, nsmul_eq_mul]; push_cast; ring
  rw [e1, e2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ p ∈ A ×ˢ B, |∑ q ∈ A ×ˢ B, E2 U V (fun w w' => dE H P P' p.1 p.2 w w' * dE H P P' q.1 q.2 w w') -
      ∑ q ∈ (A ×ˢ B).filter (fun q => p.1 ≠ q.1 ∧ p.2 ≠ q.2), c| ≤ (A.card + B.card) * s := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_product.1 hp
    have h3 : ∑ q ∈ (A ×ˢ B).filter (fun q => p.1 ≠ q.1 ∧ p.2 ≠ q.2), c =
        ∑ q ∈ (A ×ˢ B).filter (fun q => p.1 ≠ q.1 ∧ p.2 ≠ q.2), E2 U V (fun w w' => dE H P P' p.1 p.2 w w' * dE H P P' q.1 q.2 w w') := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨h4, h5, h6⟩ := mem_filter.1 hq
      obtain ⟨q1, q2⟩ := mem_product.1 h4
      exact (hc _ (hA p1) _ (hA q1) _ (hB _ p2) _ (hB _ q2) h5 h6).symm
    rw [h3, ← sum_filter_add_sum_filter_not (A ×ˢ B) (fun q => p.1 ≠ q.1 ∧ p.2 ≠ q.2), add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq => cs p hp q (mem_filter.1 hq).1).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hs
    have sub : (A ×ˢ B).filter (fun q => ¬(p.1 ≠ q.1 ∧ p.2 ≠ q.2)) ⊆ ({p.1} ×ˢ B) ∪ (A ×ˢ {p.2}) := by
      intro q hq
      obtain ⟨h4, h5⟩ := mem_filter.1 hq
      obtain ⟨q1, q2⟩ := mem_product.1 h4
      rw [mem_union, mem_product, mem_product, mem_singleton, mem_singleton]
      by_cases h6 : p.1 = q.1
      · exact .inl ⟨h6.symm, q2⟩
      · exact .inr ⟨q1, by by_contra h7; exact h5 ⟨h6, fun h => h7 h.symm⟩⟩
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_product, card_product, card_singleton, card_singleton, one_mul, mul_one] at this
    have h7 : (((A ×ˢ B).filter fun q => ¬(p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card : ℝ) ≤ B.card + A.card := by exact_mod_cast this
    linarith
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring

end Last

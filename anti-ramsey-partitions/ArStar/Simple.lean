module

public import ArStar.Profile
public import ArStar.Odd

@[expose] public section

/-! A crude inequality for one cyclic order, and basic relations for the deficiency of a family far
from a star. -/

namespace ArStar

open Finset

theorem perCycle_simple {k : ℕ} (hk : 3 ≤ k) :
    PerCycle k ((k - 1) / (k + 2)) (fun a _ => wt k a) (fun a _ => wt k a) := by
  classical
  intro J A _ hA hdis hnes
  set g : ℚ := ((k : ℚ) - 1) / (k + 2) with hg
  set B : ℚ := (((2 * k).choose (k + 1) : ℕ) : ℚ) with hB
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hg0 : 0 ≤ g := div_nonneg (by linarith) (by linarith)
  have hB0 : 0 ≤ B := by positivity
  have hG : ((2 * k).choose (k - 2) : ℚ) = g * B := by
    have h := Nat.choose_succ_right_eq (2 * k) (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega, show 2 * k - (k - 2) = k + 2 by omega] at h
    have h2 : (2 * k).choose (k + 1) = (2 * k).choose (k - 1) := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ 2 * k)]; congr 1; omega
    have h' : (B : ℚ) * ((k - 1 : ℕ) : ℚ) = (2 * k).choose (k - 2) * ((k + 2 : ℕ) : ℚ) := by
      rw [hB, h2]; exact_mod_cast h
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    rw [hg, div_mul_eq_mul_div, eq_div_iff (by linarith)]
    linarith
  let w' : ℕ → ℚ := fun j => if (A j).card < k then wt k (A j).card else if (A j).card = k then
    g * wt k k else 0
  have hw0 : ∀ j ∈ J, 0 ≤ w' j := by
    intro j hj
    have h1 := (hA j hj).2.2
    have := wt_pos (k := k) (a := (A j).card) (by omega)
    have := wt_pos (k := k) (a := k) (by omega)
    simp only [w']; split_ifs <;> positivity
  have hL : ∑ j ∈ J with (A j).card < k, wt k (A j).card +
      g * ∑ j ∈ J with (A j).card = k, wt k k = ∑ j ∈ J, w' j := by
    rw [mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [w']
    by_cases h1 : (A j).card < k
    · have : (A j).card ≠ k := by omega
      simp [h1, this]
    · simp [h1]
  rw [hL]
  let bad : ℕ → Prop := fun i => ∃ j ∈ J, before A i j ∧ (Disjoint (A i) (A j) ∨ A i ⊆ A j)
  rw [← sum_filter_add_sum_filter_not J bad]
  have hgood : ∑ j ∈ J with ¬ bad j, w' j ≤ g * B := by
    have hc : ∀ i ∈ J.filter (fun j => ¬ bad j), ∀ j ∈ J.filter (fun j => ¬ bad j), i ≠ j →
        Crossing A i j := by
      intro i hi j hj hij
      obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      have key : ∀ i j, i ∈ J → j ∈ J → ¬ bad i → before A i j → Crossing A i j := by
        intro i j hi hj hn hb
        refine ⟨fun h => hn ⟨j, hj, hb, Or.inl h⟩, fun h => hn ⟨j, hj, hb, Or.inr h⟩, fun h => ?_⟩
        have h1 : (A j).card ≤ (A i).card := card_le_card h
        have h2 : (A i).card ≤ (A j).card := by unfold before at hb; omega
        exact hn ⟨j, hj, hb, Or.inr (eq_of_subset_of_card_le h h2).ge⟩
      rcases before_or (R := A) hij with h | h
      · exact key i j hi1 hj1 hi2 h
      · exact (key j i hj1 hi1 hj2 h).symm
    have h1 := crossing_sum (k := k) (by omega) (J.filter fun j => ¬ bad j) A
      (fun j hj => by
        obtain ⟨a, b, c⟩ := hA j (mem_filter.1 hj).1
        exact ⟨a, by omega, c⟩) hc
    calc _ ≤ ∑ j ∈ J with ¬ bad j, g * B * ((1 : ℚ) / (A j).card) := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨-, b, c⟩ := hA j (mem_filter.1 hj).1
          simp only [w']
          by_cases h1 : (A j).card < k
          · rw [ite_eq_left h1, ← hG]; exact wt_le_big (by omega) h1
          · have h2 : (A j).card = k := by omega
            rw [ite_eq_right h1, ite_eq_left h2, wt_top (by omega), h2, mul_one_div, mul_div_assoc]
      _ = g * B * ∑ j ∈ J with ¬ bad j, (1 : ℚ) / (A j).card := by rw [mul_sum]
      _ ≤ g * B * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  set P1 := (J ×ˢ J).filter fun q => before A q.1 q.2 ∧ Disjoint (A q.1) (A q.2) with hP1
  set P2 := (J ×ˢ J).filter fun q => before A q.1 q.2 ∧ A q.1 ⊆ A q.2 with hP2
  have hwt0 : ∀ q ∈ J ×ˢ J, 0 ≤ wt k (A q.1).card := by
    intro q hq
    have := (hA q.1 (mem_product.1 hq).1).2.2
    exact (wt_pos (by omega)).le
  have himg : ∀ P : Finset (ℕ × ℕ), P ⊆ J ×ˢ J →
      ∑ i ∈ P.image Prod.fst, wt k (A i).card ≤ ∑ q ∈ P, wt k (A q.1).card := by
    intro P hP
    refine sum_image_le_of_nonneg (f := fun i => wt k (A i).card) (g := Prod.fst) (fun i hi => ?_)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
    exact hwt0 q (hP hq)
  have hbad : ∑ j ∈ J with bad j, w' j ≤
      ∑ q ∈ P1, wt k (A q.1).card + ∑ q ∈ P2, wt k (A q.1).card := by
    have h1 : J.filter bad ⊆ P1.image Prod.fst ∪ P2.image Prod.fst := by
      intro i hi
      obtain ⟨h1, j, h2, h3, h4⟩ := mem_filter.1 hi
      rw [mem_union, mem_image, mem_image]
      rcases h4 with h4 | h4
      · exact Or.inl ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, h3, h4⟩, rfl⟩
      · exact Or.inr ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, h3, h4⟩, rfl⟩
    have hsub : P1.image Prod.fst ∪ P2.image Prod.fst ⊆ J := by
      intro i hi
      rcases mem_union.1 hi with h | h <;> obtain ⟨q, hq, rfl⟩ := mem_image.1 h <;>
        exact (mem_product.1 (mem_filter.1 hq).1).1
    have hp : ∀ i ∈ J, 0 ≤ wt k (A i).card := fun i hi =>
      (wt_pos (by have := (hA i hi).2.2; omega)).le
    calc ∑ j ∈ J with bad j, w' j ≤ ∑ j ∈ J with bad j, wt k (A j).card := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨h1, j, h2, h3, h4⟩ := mem_filter.1 hi
          have hcj := (hA j h2).2.2
          have hci := (hA i h1).2.1
          have hle : (A i).card ≤ (A j).card := by unfold before at h3; omega
          have : (A i).card < k := by
            rcases h4 with h4 | h4
            · have := hdis i h1 j h2 h3 h4; omega
            · have := hnes i h1 j h2 h3 h4; omega
          simp only [w']; rw [ite_eq_left this]
      _ ≤ ∑ i ∈ P1.image Prod.fst ∪ P2.image Prod.fst, wt k (A i).card :=
          sum_le_sum_of_subset_of_nonneg h1 fun i hi _ => hp i (hsub hi)
      _ ≤ ∑ i ∈ P1.image Prod.fst, wt k (A i).card + ∑ i ∈ P2.image Prod.fst, wt k (A i).card := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun i hi =>
            hp i (hsub (mem_union_left _ (mem_inter.1 hi).1)))
      _ ≤ _ := add_le_add (himg _ (filter_subset _ _)) (himg _ (filter_subset _ _))
  linarith

/-- Basic relations for a family far from a star. -/
lemma far_basic {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset (Fin (2 * k + 1)))}
    {v : Fin (2 * k + 1)} {b : ℕ} (hF1 : ∀ S ∈ F, S.card = k)
    (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) (hb : F.card + b = (2 * k).choose (k - 1))
    (hv : k * F.card ≤ (2 * k + 1) * (F.filter fun S => v ∈ S).card)
    (hfr : (2 * k).choose (k - 1) ≤ 6 * (badAt k F v).card) :
    (2 * k).choose (k - 1) ≤ 6 * k * b ∨
    ∃ δ, δ + (badAt k F v).card = (2 * k - 1).choose (k - 1) ∧ δ ≤ (2 * k - 2).choose (k - 2) ∧
      (k + 1) * (2 * k).choose (k - 1) ≤ 2 * k * ((2 * k + 1) * δ + k * b) := by
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have hbl := bad_le (v := v) hk hF1 hint hb
  have e1 := card_star (by omega) hW hF1 v
  have h0 := binA (k := k) (by omega)
  have h3 : (2 * k - 1).choose (k - 1) = (2 * k - 2).choose (k - 1) + (2 * k - 2).choose (k - 2) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) - 1 = 2 * j + 2 + 1 by omega, show 2 * (j + 2) - 2 = 2 * j + 2 by omega,
      show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega, Nat.choose_succ_succ, add_comm]
  generalize (2 * k).choose (k - 1) = B at *
  generalize (2 * k - 1).choose (k - 1) = C at *
  generalize (2 * k - 2).choose (k - 1) = D at *
  generalize (2 * k - 2).choose (k - 2) = E at *
  generalize (badAt k F v).card = β at *
  generalize (F.filter fun S => v ∈ S).card = s at *
  generalize F.card = m at *
  rcases Nat.lt_or_ge β D with h | h
  · left; have := hbl h; nlinarith
  · have hβ : (2 * k + 1) * β ≤ (k + 1) * B + k * b := by
      have h1 : (2 * k + 1) * s + (2 * k + 1) * β = (2 * k + 1) * B := by rw [← mul_add, e1]
      have h2 : k * m + k * b = k * B := by rw [← mul_add, hb]
      nlinarith
    by_cases hC : β ≤ C
    swap
    · left
      have h1 : (2 * k + 1) * (C + 1) ≤ (2 * k + 1) * β := Nat.mul_le_mul_left _ (by omega)
      have h2 : (k + 1) * B ≤ (k + 1) * (6 * k * b) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    right
    refine ⟨C - β, by omega, by omega, ?_⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, C = β + δ := ⟨C - β, by omega⟩
    rw [hδ, Nat.add_sub_cancel_left]
    rw [hδ] at h0
    have h1 : (2 * k + 1) * (β + δ) ≤ (k + 1) * B + k * b + (2 * k + 1) * δ := by
      rw [mul_add]; omega
    have h2 : 2 * k * ((2 * k + 1) * (β + δ)) ≤ 2 * k * ((k + 1) * B + k * b + (2 * k + 1) * δ) :=
      Nat.mul_le_mul_left _ h1
    have h4 : 2 * k * ((2 * k + 1) * (β + δ)) = (2 * k + 1) * ((k + 1) * B) := by rw [← h0]; ring
    rw [h4] at h2
    nlinarith

end ArStar

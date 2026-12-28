module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

universe u v w

/-! Counting recursion for the first crossing of a finite urn process.
Adapted from earlier work on this problem, replacing the fixed Hoeffding
potential by a one-step exponential comparison and a cutoff.
-/

open Finset

namespace WindowSlices.Prefix

open Classical in
/-- the subsets of `[y, M)` whose count, started at `c`, meets the event -/
noncomputable def hits (M : ℕ) (E : ℕ → ℕ → Prop) (y c x : ℕ) : Finset (Finset ℕ) :=
  (powersetCard x (Ico y M)).filter fun X => ∃ y' ∈ Ico y M, E y' (c + (X ∩ Ico y y').card)

theorem mem_hits {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} {X : Finset ℕ} : X ∈ hits M E y c x ↔
    X ∈ powersetCard x (Ico y M) ∧ ∃ y' ∈ Ico y M, E y' (c + (X ∩ Ico y y').card) := by
  classical
  unfold hits; exact mem_filter

theorem hits_card {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} : ((hits M E y c x).card : ℝ) ≤ (M - y).choose x := by
  have : (hits M E y c x).card ≤ (powersetCard x (Ico y M)).card := card_le_card fun X h => (mem_hits.mp h).1
  rw [card_powersetCard, Nat.card_Ico] at this; exact_mod_cast this

theorem hits_empty {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} (h : M - y < x) : hits M E y c x = ∅ :=
  eq_empty_of_forall_notMem fun X hX => by
    have := (mem_hits.mp hX).1
    rw [powersetCard_eq_empty.mpr (by rw [Nat.card_Ico]; omega)] at this; simp at this

theorem hits_step {M : ℕ} {E : ℕ → ℕ → Prop} {y c x : ℕ} (hy : y < M) (h : ¬ E y c) :
    (hits M E y c x).card ≤ (hits M E (y + 1) c x).card + if 0 < x then (hits M E (y + 1) (c + 1) (x - 1)).card else 0 := by
  classical
  have hI : Ico y M = insert y (Ico (y + 1) M) := by ext z; simp only [mem_Ico, mem_insert]; omega
  have hsub : hits M E y c x ⊆ hits M E (y + 1) c x ∪
      if 0 < x then (hits M E (y + 1) (c + 1) (x - 1)).image (insert y) else ∅ := by
    intro X hX
    obtain ⟨h1, y', h2, h3⟩ := mem_hits.mp hX
    obtain ⟨h4, h5⟩ := mem_powersetCard.mp h1
    have hne : y' ≠ y := by rintro rfl; exact h (by simpa using h3)
    rw [mem_Ico] at h2
    have h6 : y' ∈ Ico (y + 1) M := mem_Ico.mpr (by omega)
    by_cases hyX : y ∈ X
    · have hx : 0 < x := h5 ▸ card_pos.mpr ⟨y, hyX⟩
      refine mem_union_right _ ?_
      rw [ite_eq_left hx]
      refine mem_image.mpr ⟨X.erase y, mem_hits.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, ?_⟩, y', h6, ?_⟩,
        insert_erase hyX⟩
      · have := h4 (mem_of_mem_erase hz)
        rw [hI, mem_insert] at this; exact this.resolve_left (ne_of_mem_erase hz)
      · rw [card_erase_of_mem hyX, h5]
      · have e : X ∩ Ico y y' = insert y (X.erase y ∩ Ico (y + 1) y') := by
          ext z; simp only [mem_inter, mem_Ico, mem_insert, mem_erase]
          constructor
          · rintro ⟨a, b⟩; by_cases hz : z = y
            · exact .inl hz
            · exact .inr ⟨⟨hz, a⟩, by omega⟩
          · rintro (rfl | ⟨⟨a, b⟩, c⟩)
            · exact ⟨hyX, by omega⟩
            · exact ⟨b, by omega⟩
        rw [e, card_insert_of_notMem (by simp)] at h3
        convert h3 using 1; omega
    · refine mem_union_left _ (mem_hits.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => ?_, h5⟩, y', h6, ?_⟩)
      · have := h4 hz
        rw [hI, mem_insert] at this; exact this.resolve_left fun e => hyX (e ▸ hz)
      · have e : X ∩ Ico y y' = X ∩ Ico (y + 1) y' := by
          ext z; simp only [mem_inter, mem_Ico]
          constructor
          · rintro ⟨a, b⟩; exact ⟨a, by have : z ≠ y := fun e => hyX (e ▸ a)
                                        omega⟩
          · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
        rwa [e] at h3
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  gcongr
  split
  · exact card_image_le
  · simp

theorem hits_le {M k L : ℕ} {E : ℕ → ℕ → Prop} {P : ℕ → ℕ → ℝ} {lam : ℝ}
    (hL : L < M) (hnE : ∀ y c, L < y → ¬E y c)
    (hE : ∀ y c, y ≤ L → c ≤ k → k - c ≤ M - y → E y c → lam ≤ P y c)
    (hstep : ∀ y c x : ℕ, y < L → c + x = k → x ≤ M - y →
      (x : ℝ) / (M - y) * Real.exp (P (y + 1) (c + 1)) +
        (1 - (x : ℝ) / (M - y)) * Real.exp (P (y + 1) c) ≤ Real.exp (P y c)) :
    ∀ (R y c x : ℕ), y + R = L → c + x = k →
      ((hits M E y c x).card : ℝ) ≤ ((M - y).choose x : ℝ) * Real.exp (P y c - lam) := by
  intro R
  induction R with
  | zero =>
    intro y c x hy hc
    by_cases h : E y c
    · by_cases hx : x ≤ M - y
      · have h1 := hE y c (by omega) (by omega) (by omega) h
        exact hits_card.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))
      · rw [hits_empty (by omega), card_empty]; push_cast; positivity
    · have := hits_step (x := x) (by omega : y < M) h
      have e : ∀ c x, hits M E (y + 1) c x = ∅ := fun c x => eq_empty_of_forall_notMem fun X hX => by
        obtain ⟨_, y', h1, h2⟩ := mem_hits.mp hX
        rw [mem_Ico] at h1
        exact hnE y' _ (by omega) h2
      rw [e, e, card_empty] at this
      have h0 : (hits M E y c x).card = 0 := by split at this <;> omega
      rw [h0]; push_cast; positivity
  | succ R ih =>
    intro y c x hy hc
    by_cases hx : x ≤ M - y
    swap
    · rw [hits_empty (by omega), card_empty]; push_cast; positivity
    by_cases h : E y c
    · have h1 := hE y c (by omega) (by omega) (by omega) h
      exact hits_card.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))
    · have h1 := hits_step (x := x) (by omega : y < M) h
      have h2 := ih (y + 1) c x (by omega) hc
      have hp := hstep y c x (by omega) hc hx
      obtain ⟨Q, hQ⟩ : ∃ Q, M - y = Q + 1 := ⟨M - y - 1, by omega⟩
      have hQ' : M - (y + 1) = Q := by omega
      have hQr : (M : ℝ) - y = Q + 1 := by rw [← Nat.cast_sub (by omega), hQ]; push_cast; ring
      have hQp : (0 : ℝ) < Q + 1 := by positivity
      rw [hQ'] at h2
      rw [hQ, Real.exp_sub]
      rw [Real.exp_sub] at h2
      rw [hQr] at hp
      have hel := Real.exp_pos lam
      have hch : ((Q + 1).choose x : ℝ) * (1 - x / (Q + 1)) = Q.choose x := by
        rw [hQ] at hx
        have := Nat.choose_mul_succ_eq Q x
        have h3 : (Q.choose x : ℝ) * (Q + 1) = (Q + 1).choose x * (Q + 1 - x) := by
          have : ((Q.choose x * (Q + 1) : ℕ) : ℝ) = ((Q + 1).choose x * (Q + 1 - x) : ℕ) := by exact_mod_cast this
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx] at this; push_cast at this; exact this
        field_simp; linarith
      have h1' : ((hits M E y c x).card : ℝ) ≤ (hits M E (y + 1) c x).card +
          if 0 < x then ((hits M E (y + 1) (c + 1) (x - 1)).card : ℝ) else 0 := by
        have : ((hits M E y c x).card : ℝ) ≤ (((hits M E (y + 1) c x).card +
          if 0 < x then (hits M E (y + 1) (c + 1) (x - 1)).card else 0 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; exact this
      have h3 : (if 0 < x then ((hits M E (y + 1) (c + 1) (x - 1)).card : ℝ) else 0) ≤
          ((Q + 1).choose x : ℝ) * (x / (Q + 1)) * (Real.exp (P (y + 1) (c + 1)) / Real.exp lam) := by
        split
        · next hx0 =>
          have h4 := ih (y + 1) (c + 1) (x - 1) (by omega) (by omega)
          rw [hQ', Real.exp_sub] at h4
          obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
          have h5 : ((Q + 1).choose (x' + 1) : ℝ) * (((x' + 1 : ℕ) : ℝ) / (Q + 1)) = Q.choose x' := by
            have : ((Q + 1 : ℕ) * Q.choose x' : ℝ) = (Q + 1).choose (x' + 1) * (x' + 1 : ℕ) := by
              exact_mod_cast Nat.add_one_mul_choose_eq Q x'
            push_cast at this ⊢; field_simp; linarith
          rw [h5]; exact h4
        · positivity
      calc _ ≤ _ := h1'
        _ ≤ Q.choose x * (Real.exp (P (y + 1) c) / Real.exp lam) + _ := add_le_add h2 h3
        _ = ((Q + 1).choose x : ℝ) * ((x / (Q + 1)) * Real.exp (P (y + 1) (c + 1)) +
            (1 - x / (Q + 1)) * Real.exp (P (y + 1) c)) / Real.exp lam := by rw [← hch]; ring
        _ ≤ ((Q + 1).choose x : ℝ) * Real.exp (P y c) / Real.exp lam := by gcongr
        _ = _ := by ring

end WindowSlices.Prefix

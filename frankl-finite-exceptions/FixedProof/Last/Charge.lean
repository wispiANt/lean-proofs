module

public import FixedProof.Last.WeightC

@[expose] public section

/-! Lemma 28 (a): members of offset more than `s` are at least as many as missing sets of offset at most `-(r-1) s`. -/
open Finset

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem rank_le_d (hF : Sized d F) {X : Finset (Fin n)} (hX : X ∈ F) : (X ∩ inside n m).card ≤ d :=
  (card_le_card inter_subset_left).trans (hF X hX).le

/-- `U(s)` as a count -/
theorem upper_eq (hF : Sized d F) (hd : d + m ≤ n) (h0 : 0 < d) (s : ℕ) :
    upper m d K F s = ((F.filter fun X => K + s < (X ∩ inside n m).card).card : ℝ) / n.choose d := by
  unfold upper
  rw [sum_congr rfl fun a _ => weight_mul_acc (by omega) F hF hd h0, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun X => (X ∩ inside n m).card)
    (t := (range (d + 1)).filter (K + s < ·)) (fun X hX => by
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hX ⊢
      exact ⟨by have := rank_le_d (m := m) hF hX.1; omega, hX.2⟩)]
  push_cast
  refine sum_congr rfl fun a ha => ?_
  congr 2; ext X; simp only [mem_filter] at ha ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩

/-- the missing sets of one rank -/
theorem weight_mul_rej (hF : Sized d F) (hd : d + m ≤ n) (h0 : 0 < d) {a : ℕ} (had : a ≤ d) :
    weight n d m a * (1 - acc m d F a) = (((slice n m d a).filter fun X => X ∉ F).card : ℝ) / n.choose d := by
  rw [mul_sub, mul_one, weight_mul_acc (by omega) F hF hd h0, weight, ite_eq_left had, ← card_slice (by omega) had,
    ← sub_div]
  congr 1
  rw [sub_eq_iff_eq_add]
  have e : (F.filter fun X => (X ∩ inside n m).card = a) = (slice n m d a).filter fun X => X ∈ F := by
    ext X; simp only [mem_filter, mem_slice]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hF X h1, h2⟩, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.2⟩⟩
  rw [e, add_comm]
  exact_mod_cast (card_filter_add_card_filter_not (s := slice n m d a) (fun X => X ∈ F)).symm

/-- `Λ(s)` as a count -/
theorem lower_eq (hF : Sized d F) (hd : d + m ≤ n) (h0 : 0 < d) (s : ℕ) : lower m d K F s =
    ((univ.filter fun X : Finset (Fin n) => X.card = d ∧ (X ∩ inside n m).card + s ≤ K ∧ X ∉ F).card : ℝ) / n.choose d := by
  unfold lower
  rw [sum_congr rfl fun a ha => weight_mul_rej hF hd h0 (by simp only [mem_filter, mem_range] at ha; omega), ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun X => (X ∩ inside n m).card)
    (t := (range (d + 1)).filter (· + s ≤ K)) (fun X hX => by
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range, mem_univ, true_and] at hX ⊢
      exact ⟨by have := card_le_card (inter_subset_left (s₁ := X) (s₂ := inside n m)); omega, hX.2.1⟩)]
  push_cast
  refine sum_congr rfl fun a ha => ?_
  congr 2; ext X; simp only [mem_filter, mem_slice, mem_univ, true_and] at ha ⊢
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h2⟩
  · rintro ⟨⟨h1, _, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- a union of sets with at most `K r` labels in `[m]` in total -/
theorem union_le (hm : m ≤ n) (X : Fin r → Finset (Fin n)) :
    (univ.biUnion X).card ≤ ∑ i, (X i ∩ inside n m).card + (n - m) := by
  have h1 : univ.biUnion X ⊆ (univ.biUnion fun i => X i ∩ inside n m) ∪ (inside n m)ᶜ := fun x hx => by
    rw [mem_biUnion] at hx; obtain ⟨i, hi, hx⟩ := hx
    by_cases h : x ∈ inside n m
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hx, h⟩⟩)
    · exact mem_union_right _ (mem_compl.mpr h)
  calc _ ≤ _ := card_le_card h1
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by rw [card_outside hm]; gcongr; exact card_biUnion_le

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

/-- Lemma 28 (a) -/
theorem charge (s : ℕ) : lower m d K F ((r - 1) * s) ≤ upper m d K F s := by
  classical
  have hr := c.hr
  have hm := c.hm
  have hdm := c.hdm
  rw [lower_eq c.sized c.hdm c.hd0, upper_eq c.sized c.hdm c.hd0]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  set A := F.filter fun X => (X ∩ inside n m).card ≤ K + s
  set A' := F.filter fun X => K + s < (X ∩ inside n m).card
  set B := univ.filter fun X : Finset (Fin n) => X.card = d ∧ (X ∩ inside n m).card + (r - 1) * s ≤ K ∧ X ∉ F
  have hA : A.card + A'.card = F.card := by
    have := card_filter_add_card_filter_not (s := F) (fun X => (X ∩ inside n m).card ≤ K + s)
    simpa only [not_le] using this
  have hAB : Disjoint A B := by
    rw [disjoint_left]; intro X h1 h2
    exact (mem_filter.mp h2).2.2.2 (mem_filter.mp h1).1
  have hG := c.largest (A ∪ B) (fun X hX => by
      rcases mem_union.mp hX with h | h
      · exact c.sized X (mem_filter.mp h).1
      · exact (mem_filter.mp h).2.1) (fun X hX => by
      by_cases hall : ∀ i, X i ∈ F
      · exact c.feasible X hall
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : (X i ∩ inside n m).card + (r - 1) * s ≤ K := by
        rcases mem_union.mp (hX i) with h | h
        · exact absurd (mem_filter.mp h).1 hi
        · exact (mem_filter.mp h).2.2.1
      have h2 : ∀ j, (X j ∩ inside n m).card ≤ K + s := fun j => by
        rcases mem_union.mp (hX j) with h | h
        · exact (mem_filter.mp h).2
        · have := (mem_filter.mp h).2.2.1; omega
      have h3 := union_le (m := m) (by omega) X
      have h4 : ∑ j, (X j ∩ inside n m).card ≤ r * K := by
        rw [← add_sum_erase _ _ (mem_univ i)]
        have h5 : ∑ j ∈ univ.erase i, (X j ∩ inside n m).card ≤ (r - 1) * (K + s) := by
          refine (sum_le_card_nsmul _ _ (K + s) fun j _ => h2 j).trans ?_
          rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul]
        obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
        rw [Nat.add_sub_cancel] at h1 h5
        nlinarith
      omega)
  rw [card_union_of_disjoint hAB] at hG
  omega

end Cut
end Last

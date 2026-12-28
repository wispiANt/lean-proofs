module

public import Joined.LastTools.Slice

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowCompare

variable {α : Type*} [DecidableEq α] {V : Finset α} {a : ℕ}

-- The marked-subset double counts are adapted from earlier work on this problem
/-- the basic double count: pairs (set, removed point) and pairs (set, new point) -/
theorem sum_slice_extension (V : Finset α) (a : ℕ) (F : Finset α → α → ℝ) :
    ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, F (S.erase x) x =
      ∑ A ∈ V.powersetCard a, ∑ x ∈ V \ A, F A x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    refine ⟨⟨(erase_subset _ _).trans h.1.1, ?_⟩, h.1.1 h.2, notMem_erase _ _⟩
    rw [card_erase_of_mem h.2, h.1.2]; rfl
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    refine ⟨⟨insert_subset h.2.1 h.1.1, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem h.2.2, h.1.2]
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨S, x⟩ h
    rfl

/-- the same with averages -/
theorem smean_slice_extension (h : a + 1 ≤ V.card) (F : Finset α → α → ℝ) :
    smean V (a+1) (fun S => ∑ x ∈ S, F (S.erase x) x) * (V.card - a) =
      smean V a (fun A => ∑ x ∈ V \ A, F A x) * (a+1) := by
  rw [smean_eq, smean_eq]
  rw [sum_slice_extension]
  have h1 : 0 < (V.card.choose (a+1) : ℝ) := by exact_mod_cast Nat.choose_pos h
  have h2 : 0 < (V.card.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : a ≤ V.card)
  have h3 : (V.card.choose (a+1) : ℝ) * (a+1) = V.card.choose a * (V.card - a) := by
    have := Nat.choose_succ_right_eq V.card a
    rw [← Nat.cast_sub (by omega : a ≤ V.card)]
    exact_mod_cast this
  field_simp
  linear_combination (-∑ A ∈ powersetCard a V, ∑ x ∈ V \ A, F A x) * h3

/-- fibre over a point: `Σ_{A} Σ_{x ∈ A}` = `Σ_{x ∈ V}` over sets through `x` -/
theorem sum_slice_marked (V : Finset α) (a : ℕ) (F : Finset α → α → ℝ) :
    ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, F S x =
      ∑ x ∈ V, ∑ A ∈ (V.erase x).powersetCard a, F (insert x A) x := by
  have h1 : ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, F S x =
      ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, (fun B y => F (insert y B) y) (S.erase x) x := by
    refine sum_congr rfl fun S _ => sum_congr rfl fun x hx => ?_
    simp only [insert_erase hx]
  rw [h1, sum_slice_extension V a (fun B y => F (insert y B) y)]
  refine sum_comm' fun A x => ?_
  simp only [mem_powersetCard, mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨fun z hz => mem_erase.mpr ⟨fun e => h4 (e ▸ hz), h1 hz⟩, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1.trans (erase_subset _ _), h2⟩, h3, fun h => (mem_erase.mp (h1 h)).1 rfl⟩

theorem smean_slice_marked (h : a + 1 ≤ V.card) (F : Finset α → α → ℝ) :
    smean V (a+1) (fun S => ∑ x ∈ S, F S x) =
      (a+1) / V.card * ∑ x ∈ V, smean (V.erase x) a (fun A => F (insert x A) x) := by
  have hV : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have h1 : 0 < (V.card.choose (a+1) : ℝ) := by exact_mod_cast Nat.choose_pos h
  have h2 : (0:ℝ) < (V.card - 1).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (V.card : ℝ) * (V.card - 1).choose a = V.card.choose (a+1) * (a+1) := by
    have := Nat.add_one_mul_choose_eq (V.card - 1) a
    rw [show V.card - 1 + 1 = V.card by omega] at this
    exact_mod_cast this
  have h4 : ∑ x ∈ V, smean (V.erase x) a (fun A => F (insert x A) x) =
      (∑ x ∈ V, ∑ A ∈ (V.erase x).powersetCard a, F (insert x A) x) / (V.card - 1).choose a := by
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [smean_eq, card_erase_of_mem hx]
  rw [h4, ← sum_slice_marked, smean_eq, div_mul_div_comm, h3, mul_comm _ ((a:ℝ)+1), mul_div_mul_left _ _ (by positivity)]

theorem smean_extend {V : Finset α} {a : ℕ} (h : a + 1 ≤ V.card)
    (f : Finset α → ℝ) :
    smean V a (fun A => 𝔼 x ∈ V \ A, f (insert x A)) = smean V (a+1) f := by
  let F (A : Finset α) (x : α) := f (insert x A)
  have h₁ := smean_slice_extension h F
  have h₂ : smean V (a+1) (fun S => ∑ x ∈ S, F (S.erase x) x) =
      (a+1 : ℝ) * smean V (a+1) f := by
    rw [← smean_mul_left]
    apply smean_congr
    intro S _ hS
    simp only [F]
    calc
      _ = ∑ _x ∈ S, f S := sum_congr rfl fun x hx => by rw [insert_erase hx]
      _ = _ := by simp [hS, nsmul_eq_mul]
  rw [h₂] at h₁
  have h₃ : smean V a (fun A => ∑ x ∈ V \ A, F A x) =
      ((V.card : ℝ) - a) * smean V a (fun A => 𝔼 x ∈ V \ A, F A x) := by
    rw [← smean_mul_left]
    apply smean_congr
    intro A hA hcard
    have hpos : 0 < ((V \ A).card : ℝ) := by
      exact_mod_cast (show 0 < (V \ A).card by rw [card_sdiff_of_subset hA, hcard]; omega)
    rw [expect_eq_sum_div_card, ← Nat.cast_sub (by omega : a ≤ V.card), ← hcard,
      ← card_sdiff_of_subset hA]
    field_simp
  rw [h₃] at h₁
  have hV : (0 : ℝ) < (V.card : ℝ) - a := by
    have : (a : ℝ) < V.card := by exact_mod_cast (show a < V.card by omega)
    linarith
  exact mul_left_cancel₀ (show ((a+1 : ℝ) * ((V.card : ℝ) - a)) ≠ 0 by positivity)
    (by linear_combination -h₁)

theorem smean_mark_average {V : Finset α} {a : ℕ} (h : a + 1 ≤ V.card)
    (f : Finset α → ℝ) :
    (𝔼 x ∈ V, smean (V.erase x) a (fun A => f (insert x A))) = smean V (a+1) f := by
  have h₁ := smean_slice_marked h (fun S _ => f S)
  have h₂ : smean V (a+1) (fun S => ∑ _x ∈ S, f S) = (a+1 : ℝ) * smean V (a+1) f := by
    rw [← smean_mul_left]
    exact smean_congr fun S _ hS => by simp [hS, nsmul_eq_mul]
  rw [h₂] at h₁
  rw [expect_eq_sum_div_card]
  exact mul_left_cancel₀ (show (a+1 : ℝ) ≠ 0 by positivity) (by linear_combination -h₁)

end WindowCompare

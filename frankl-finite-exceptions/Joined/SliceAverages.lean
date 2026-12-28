module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Averages over the `a`-subsets of a finite set, and the basic double counts. -/
open Finset
namespace WindowRanks

variable {α : Type*} [DecidableEq α]

/-- average of `f` over the `a`-subsets of `V` -/
noncomputable def sliceAvg (V : Finset α) (a : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ A ∈ V.powersetCard a, f A) / V.card.choose a

variable {V : Finset α} {a b m : ℕ} {f g : Finset α → ℝ}

theorem choose_pos' (h : a ≤ V.card) : (0:ℝ) < V.card.choose a := by
  exact_mod_cast Nat.choose_pos h

theorem avg_congr (h : ∀ A ⊆ V, A.card = a → f A = g A) : sliceAvg V a f = sliceAvg V a g := by
  unfold sliceAvg
  rw [sum_congr rfl fun A hA => h A (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2]

theorem avg_mono (h : ∀ A ⊆ V, A.card = a → f A ≤ g A) : sliceAvg V a f ≤ sliceAvg V a g := by
  unfold sliceAvg
  gcongr with A hA
  exact h A (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2

theorem avg_nonneg (h : ∀ A ⊆ V, A.card = a → 0 ≤ f A) : 0 ≤ sliceAvg V a f := by
  unfold sliceAvg
  refine div_nonneg (sum_nonneg fun A hA => ?_) (Nat.cast_nonneg _)
  exact h A (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2

theorem avg_const (h : a ≤ V.card) (c : ℝ) : sliceAvg V a (fun _ => c) = c := by
  unfold sliceAvg
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  have := choose_pos' h
  field_simp

theorem avg_add : sliceAvg V a (fun A => f A + g A) = sliceAvg V a f + sliceAvg V a g := by
  unfold sliceAvg; rw [sum_add_distrib, add_div]

theorem avg_sub : sliceAvg V a (fun A => f A - g A) = sliceAvg V a f - sliceAvg V a g := by
  unfold sliceAvg; rw [sum_sub_distrib, sub_div]

theorem avg_mul_left (c : ℝ) : sliceAvg V a (fun A => c * f A) = c * sliceAvg V a f := by
  unfold sliceAvg; rw [← mul_sum, mul_div_assoc]

theorem avg_mul_right (c : ℝ) : sliceAvg V a (fun A => f A * c) = sliceAvg V a f * c := by
  unfold sliceAvg; rw [← sum_mul, div_mul_eq_mul_div]

theorem avg_sum {ι : Type*} (s : Finset ι) (F : ι → Finset α → ℝ) :
    sliceAvg V a (fun A => ∑ i ∈ s, F i A) = ∑ i ∈ s, sliceAvg V a (F i) := by
  unfold sliceAvg; rw [sum_comm, sum_div]

theorem avg_le (ha : a ≤ V.card) {c : ℝ} (h : ∀ A ⊆ V, A.card = a → f A ≤ c) :
    sliceAvg V a f ≤ c := (avg_mono h).trans_eq (avg_const ha c)

theorem le_avg (ha : a ≤ V.card) {c : ℝ} (h : ∀ A ⊆ V, A.card = a → c ≤ f A) :
    c ≤ sliceAvg V a f := (avg_const ha c).symm.trans_le (avg_mono h)

/-- some set is at most the average -/
theorem exists_le_avg (ha : a ≤ V.card) {c : ℝ} (h : sliceAvg V a f ≤ c) :
    ∃ A ⊆ V, A.card = a ∧ f A ≤ c := by
  by_contra hn
  push Not at hn
  have hne : (V.powersetCard a).Nonempty := powersetCard_nonempty.mpr ha
  have h1 := sum_lt_sum_of_nonempty hne (f := fun _ => c) (g := f) fun A hA =>
    hn A (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2
  rw [sum_const, card_powersetCard, nsmul_eq_mul] at h1
  unfold sliceAvg at h
  rw [div_le_iff₀ (choose_pos' ha)] at h
  linarith

theorem avg_self : sliceAvg V V.card f = f V := by
  unfold sliceAvg; simp

theorem avg_zero : sliceAvg V 0 f = f ∅ := by
  unfold sliceAvg; simp

/-- Cauchy–Schwarz -/
theorem avg_mul_sq : sliceAvg V a (fun A => f A * g A) ^ 2 ≤
    sliceAvg V a (fun A => f A ^ 2) * sliceAvg V a (fun A => g A ^ 2) := by
  unfold sliceAvg
  rw [div_mul_div_comm, div_pow, ← pow_two]
  gcongr
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- the basic double count: pairs (set, removed point) and pairs (set, new point) -/
theorem sum_pair (V : Finset α) (a : ℕ) (F : Finset α → α → ℝ) :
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
theorem avg_pair (h : a + 1 ≤ V.card) (F : Finset α → α → ℝ) :
    sliceAvg V (a+1) (fun S => ∑ x ∈ S, F (S.erase x) x) * (V.card - a) =
      sliceAvg V a (fun A => ∑ x ∈ V \ A, F A x) * (a+1) := by
  unfold sliceAvg
  rw [sum_pair]
  have h1 := choose_pos' h
  have h2 := choose_pos' (V := V) (a := a) (by omega)
  have h3 : (V.card.choose (a+1) : ℝ) * (a+1) = V.card.choose a * (V.card - a) := by
    have := Nat.choose_succ_right_eq V.card a
    rw [← Nat.cast_sub (by omega : a ≤ V.card)]
    exact_mod_cast this
  field_simp
  linear_combination (-∑ A ∈ powersetCard a V, ∑ x ∈ V \ A, F A x) * h3

/-- fibre over a point: `Σ_{A} Σ_{x ∈ A}` = `Σ_{x ∈ V}` over sets through `x` -/
theorem sum_mem (V : Finset α) (a : ℕ) (F : Finset α → α → ℝ) :
    ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, F S x =
      ∑ x ∈ V, ∑ A ∈ (V.erase x).powersetCard a, F (insert x A) x := by
  have h1 : ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, F S x =
      ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, (fun B y => F (insert y B) y) (S.erase x) x := by
    refine sum_congr rfl fun S _ => sum_congr rfl fun x hx => ?_
    simp only [insert_erase hx]
  rw [h1, sum_pair V a (fun B y => F (insert y B) y)]
  refine sum_comm' fun A x => ?_
  simp only [mem_powersetCard, mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨fun z hz => mem_erase.mpr ⟨fun e => h4 (e ▸ hz), h1 hz⟩, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1.trans (erase_subset _ _), h2⟩, h3, fun h => (mem_erase.mp (h1 h)).1 rfl⟩

theorem avg_mem (h : a + 1 ≤ V.card) (F : Finset α → α → ℝ) :
    sliceAvg V (a+1) (fun S => ∑ x ∈ S, F S x) =
      (a+1) / V.card * ∑ x ∈ V, sliceAvg (V.erase x) a (fun A => F (insert x A) x) := by
  have hV : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have h1 := choose_pos' h
  have h2 : (0:ℝ) < (V.card - 1).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (V.card : ℝ) * (V.card - 1).choose a = V.card.choose (a+1) * (a+1) := by
    have := Nat.add_one_mul_choose_eq (V.card - 1) a
    rw [show V.card - 1 + 1 = V.card by omega] at this
    exact_mod_cast this
  have h4 : ∑ x ∈ V, sliceAvg (V.erase x) a (fun A => F (insert x A) x) =
      (∑ x ∈ V, ∑ A ∈ (V.erase x).powersetCard a, F (insert x A) x) / (V.card - 1).choose a := by
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    unfold sliceAvg
    rw [card_erase_of_mem hx]
  rw [h4, ← sum_mem, sliceAvg, div_mul_div_comm, h3, mul_comm _ ((a:ℝ)+1), mul_div_mul_left _ _ (by positivity)]

/-- split at a point -/
theorem avg_split {v : α} (hv : v ∈ V) (h : a + 1 ≤ V.card) (f : Finset α → ℝ) :
    sliceAvg V (a+1) f = (a+1) / V.card * sliceAvg (V.erase v) a (fun A => f (insert v A)) +
      (1 - (a+1) / V.card) * sliceAvg (V.erase v) (a+1) f := by
  have hV : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have hc : (V.erase v).card + 1 = V.card := card_erase_add_one hv
  have hc' : (V.card:ℝ) = (V.erase v).card + 1 := by exact_mod_cast hc.symm
  have hs : ∑ S ∈ V.powersetCard (a+1), f S =
      ∑ S ∈ (V.erase v).powersetCard (a+1), f S + ∑ A ∈ (V.erase v).powersetCard a, f (insert v A) := by
    conv_lhs => rw [← insert_erase hv]
    rw [powersetCard_succ_insert (notMem_erase v V), sum_union]
    · congr 1
      refine sum_image fun A hA B hB hAB => ?_
      have h1 : ∀ A ∈ ((V.erase v).powersetCard a : Finset _), v ∉ A := fun A hA h =>
        (mem_erase.mp ((mem_powersetCard.mp hA).1 h)).1 rfl
      rw [← erase_insert (h1 A hA), hAB, erase_insert (h1 B hB)]
    · rw [disjoint_left]
      intro S hS hS'
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS'
      exact (mem_erase.mp ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))).1 rfl
  have h1 := choose_pos' h
  have h2 : (0:ℝ) < (V.erase v).card.choose a := choose_pos' (by omega)
  have h3 : ((V.erase v).card + 1 : ℝ) * (V.erase v).card.choose a = V.card.choose (a+1) * (a+1) := by
    have := Nat.add_one_mul_choose_eq (V.erase v).card a
    rw [hc] at this
    rw [← hc']
    exact_mod_cast this
  unfold sliceAvg
  rw [hs]
  rcases Nat.lt_or_ge (V.erase v).card (a+1) with h5 | h5
  · have h6 : (V.erase v).card = a := by omega
    have h7 : V.card = a + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt h5, powersetCard_eq_empty.mpr h5, h7, h6]
    have : (a:ℝ)+1 ≠ 0 := by positivity
    simp [this]
  · have h6 := choose_pos' h5
    have h7 : (V.card.choose (a+1) : ℝ) * (V.card - (a+1)) = V.card * (V.erase v).card.choose (a+1) := by
      have := Nat.choose_mul_succ_eq (V.erase v).card (a+1)
      rw [hc] at this
      have e : ((V.card - (a+1) : ℕ):ℝ) = V.card - (a+1) := by rw [Nat.cast_sub h]; push_cast; ring
      rw [← e, mul_comm (V.card:ℝ)]
      exact_mod_cast this.symm
    have h8 : (a+1:ℝ)/V.card / (V.erase v).card.choose a = 1 / V.card.choose (a+1) := by
      rw [← hc'] at h3
      field_simp; linarith
    have h9 : (1-(a+1:ℝ)/V.card) / (V.erase v).card.choose (a+1) = 1 / V.card.choose (a+1) := by
      field_simp; linarith
    rw [mul_div_assoc', mul_div_assoc', mul_div_right_comm, mul_div_right_comm, h8, h9]
    ring

/-- complements -/
theorem avg_compl (h : b ≤ V.card) (F : Finset α → ℝ) :
    sliceAvg V b (fun B => F (V \ B)) = sliceAvg V (V.card - b) F := by
  unfold sliceAvg
  rw [Nat.choose_symm h]
  congr 1
  refine sum_nbij' (fun B => V \ B) (fun B => V \ B) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B hB
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset h1, h2]⟩
  · intro B hB
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset h1, h2]; omega⟩
  · intro B hB
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1
  · intro B hB
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1

end WindowRanks

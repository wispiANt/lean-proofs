module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Tuza

structure Strategy where
  k : ℕ
  t : ℕ
  d : ℕ
  weight : ℕ

def Strategy.Valid (s : Strategy) : Prop :=
  s.k ≤ s.t ∧ s.t ≤ s.d ∧ 3 * s.k ≤ 177 ∧ 2 * s.k + s.d ≤ 177 ∧
    s.k + s.t + s.d ≤ 177

instance (s : Strategy) : Decidable s.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Mixture numerators over the common denominator 10944. -/
def mixture : List Strategy := [
  ⟨0, 79, 98, 60⟩,
  ⟨0, 83, 94, 332⟩,
  ⟨0, 84, 93, 126⟩,
  ⟨0, 88, 89, 70⟩,
  ⟨2, 85, 90, 210⟩,
  ⟨3, 78, 96, 210⟩,
  ⟨4, 76, 97, 210⟩,
  ⟨5, 84, 88, 70⟩,
  ⟨5, 85, 87, 140⟩,
  ⟨6, 73, 98, 140⟩,
  ⟨6, 76, 95, 70⟩,
  ⟨7, 80, 90, 210⟩,
  ⟨8, 71, 98, 210⟩,
  ⟨9, 71, 97, 140⟩,
  ⟨9, 73, 95, 70⟩,
  ⟨10, 75, 92, 210⟩,
  ⟨11, 70, 96, 208⟩,
  ⟨11, 83, 83, 2⟩,
  ⟨12, 74, 91, 210⟩,
  ⟨13, 71, 93, 70⟩,
  ⟨13, 80, 84, 140⟩,
  ⟨14, 68, 95, 210⟩,
  ⟨15, 69, 93, 84⟩,
  ⟨15, 80, 82, 93⟩,
  ⟨15, 81, 81, 33⟩,
  ⟨16, 72, 89, 210⟩,
  ⟨17, 72, 88, 210⟩,
  ⟨18, 67, 92, 210⟩,
  ⟨19, 64, 94, 89⟩,
  ⟨19, 77, 81, 121⟩,
  ⟨20, 66, 91, 210⟩,
  ⟨21, 69, 87, 191⟩,
  ⟨21, 77, 79, 19⟩,
  ⟨22, 73, 82, 210⟩,
  ⟨23, 68, 86, 210⟩,
  ⟨24, 65, 88, 70⟩,
  ⟨24, 76, 77, 140⟩,
  ⟨25, 74, 78, 210⟩,
  ⟨26, 65, 86, 210⟩,
  ⟨27, 66, 84, 98⟩,
  ⟨27, 75, 75, 105⟩,
  ⟨28, 70, 79, 217⟩,
  ⟨29, 66, 82, 117⟩,
  ⟨29, 67, 81, 93⟩,
  ⟨30, 47, 100, 210⟩,
  ⟨31, 46, 100, 210⟩,
  ⟨32, 43, 102, 210⟩,
  ⟨33, 43, 101, 56⟩,
  ⟨33, 45, 99, 154⟩,
  ⟨34, 41, 102, 210⟩,
  ⟨35, 39, 103, 54⟩,
  ⟨35, 43, 99, 156⟩,
  ⟨36, 40, 101, 210⟩,
  ⟨37, 37, 103, 127⟩,
  ⟨38, 38, 101, 153⟩,
  ⟨39, 39, 99, 122⟩,
  ⟨40, 40, 97, 70⟩,
  ⟨41, 41, 95, 70⟩,
  ⟨42, 42, 93, 139⟩,
  ⟨44, 44, 89, 140⟩,
  ⟨45, 45, 87, 89⟩,
  ⟨46, 46, 85, 70⟩,
  ⟨47, 47, 83, 70⟩,
  ⟨48, 48, 81, 140⟩,
  ⟨49, 49, 79, 101⟩,
  ⟨49, 64, 64, 58⟩,
  ⟨50, 50, 77, 140⟩,
  ⟨51, 63, 63, 210⟩,
  ⟨52, 61, 64, 210⟩,
  ⟨53, 62, 62, 210⟩,
  ⟨54, 54, 69, 140⟩,
  ⟨55, 55, 67, 117⟩,
  ⟨55, 61, 61, 35⟩,
  ⟨56, 56, 65, 140⟩,
  ⟨57, 60, 60, 210⟩,
  ⟨58, 58, 61, 140⟩,
  ⟨59, 59, 59, 105⟩
]

theorem mixture_valid : ∀ s ∈ mixture, s.Valid := by decide +kernel

theorem mixture_weight : (mixture.map Strategy.weight).sum = 10944 := by decide +kernel

/-- Deletion probability in quarter units, away from the separately protected zero. -/
def quarters {α : Type*} [LE α] [DecidableLE α] (k t d z : α) : ℕ :=
  if d ≤ z then 4 else if t ≤ z then 3 else if k ≤ z then 2 else 0

def numerator (j : ℕ) : ℕ :=
  (mixture.map fun s => s.weight * quarters s.k s.t s.d j).sum

private theorem affine_check : ∀ j ∈ List.range' 1 102, numerator j ≤ 420 * j + 756 := by
  decide +kernel

private theorem small_check : numerator 0 = 1176 := by decide +kernel

private theorem numerator_le (j : ℕ) : numerator j ≤ 43776 := by
  have h (l : List Strategy) :
      (l.map fun s => s.weight * quarters s.k s.t s.d j).sum ≤
        4 * (l.map Strategy.weight).sum := by
    induction l with
    | nil => simp
    | cons s l ih =>
      have hb : quarters s.k s.t s.d j ≤ 4 := by
        unfold quarters
        split <;> first | decide | (split <;> first | decide | (split <;> decide))
      have hs := Nat.mul_le_mul_left s.weight hb
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mul_add, Nat.mul_comm 4 s.weight]
      omega
  simpa [numerator, mixture_weight] using h mixture

private theorem affine (j : ℕ) (hp : 0 < j) : numerator j ≤ 420 * j + 756 := by
  by_cases h : j < 103
  · exact affine_check j (List.mem_range'_1.mpr (by omega))
  · have := numerator_le j
    omega

open Classical in
noncomputable def prob (s : Strategy) (z : ℝ) : ℝ :=
  if z = 0 then 0 else (quarters (s.k : ℝ) (s.t : ℝ) (s.d : ℝ) z : ℝ) / 4

noncomputable def profile (z : ℝ) : ℝ :=
  (mixture.map fun s => (s.weight : ℝ) * prob s z).sum / 10944

theorem profile_zero : profile 0 = 0 := by
  simp [profile, prob]

private theorem profile_floor {z : ℝ} (hz : 0 < z) :
    profile z = (numerator ⌊z⌋₊ : ℝ) / 43776 := by
  have threshold (n : ℕ) : (n : ℝ) ≤ z ↔ n ≤ ⌊z⌋₊ := Nat.le_floor_iff hz.le |>.symm
  have h (l : List Strategy) :
      (l.map fun s => (s.weight : ℝ) * prob s z).sum =
        ((l.map fun s => s.weight * quarters s.k s.t s.d ⌊z⌋₊).sum : ℝ) / 4 := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]
      simp only [prob,
        ite_eq_right hz.ne', quarters, threshold]
      ring
  rw [profile, h, numerator]
  ring

private theorem profile_le_one {z : ℝ} (hz : 0 ≤ z) : profile z ≤ 1 := by
  rcases hz.eq_or_lt with h | h
  · simp [← h, profile_zero]
  · rw [profile_floor h]
    have hh : (numerator ⌊z⌋₊ : ℝ) ≤ 43776 := by exact_mod_cast numerator_le ⌊z⌋₊
    linarith

private theorem regular_le {z : ℝ} (hz : 0 ≤ z) (hn : ¬ (0 < z ∧ z < 1)) :
    profile z ≤ (420 * (⌊z⌋₊ : ℕ) + 756 : ℝ) / 43776 := by
  rcases hz.eq_or_lt with h | h
  · rw [← h, profile_zero]
    positivity
  · rw [profile_floor h]
    have hh : (numerator ⌊z⌋₊ : ℝ) ≤ 420 * (⌊z⌋₊ : ℕ) + 756 := by
      have hz1 : (1 : ℝ) ≤ z := le_of_not_gt (fun hlt => hn ⟨h, hlt⟩)
      have hf : 1 ≤ ⌊z⌋₊ := (Nat.le_floor_iff hz).mpr (by simpa using hz1)
      exact_mod_cast affine ⌊z⌋₊ hf
    linarith

private theorem small_value {z : ℝ} (hp : 0 < z) (hs : z < 1) :
    profile z = 1176 / 43776 := by
  have h : ⌊z⌋₊ = 0 := by
    have : ⌊z⌋₊ < 1 := (Nat.floor_lt hp.le).mpr (by simpa using hs)
    omega
  rw [profile_floor hp, h, small_check]
  norm_num

/-- The sum of the three payoffs on a tight triangle is at most 7/4.
Inputs are fractional cover coordinates scaled by 177. -/
theorem tight_profile {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a + b + c = 177) : profile a + profile b + profile c ≤ 7 / 4 := by
  by_cases hab : 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1
  · rw [small_value hab.1 hab.2.1, small_value hab.2.2.1 hab.2.2.2]
    linarith [profile_le_one hc]
  by_cases hac : 0 < a ∧ a < 1 ∧ 0 < c ∧ c < 1
  · rw [small_value hac.1 hac.2.1, small_value hac.2.2.1 hac.2.2.2]
    linarith [profile_le_one hb]
  by_cases hbc : 0 < b ∧ b < 1 ∧ 0 < c ∧ c < 1
  · rw [small_value hbc.1 hbc.2.1, small_value hbc.2.2.1 hbc.2.2.2]
    linarith [profile_le_one ha]
  have fa := Nat.floor_le ha
  have fb := Nat.floor_le hb
  have fc := Nat.floor_le hc
  have strict {z : ℝ} (hp : 0 < z) (hs : z < 1) : (⌊z⌋₊ : ℝ) < z := by
    have : ⌊z⌋₊ < 1 := (Nat.floor_lt hp.le).mpr (by simpa using hs)
    have hz : ⌊z⌋₊ = 0 := by omega
    simpa [hz] using hp
  have int_bound (h : (⌊a⌋₊ : ℝ) + ⌊b⌋₊ + ⌊c⌋₊ < 177) :
      (⌊a⌋₊ : ℝ) + ⌊b⌋₊ + ⌊c⌋₊ ≤ 176 := by
    have hn : ⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ < 177 := by exact_mod_cast h
    exact_mod_cast (show ⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ ≤ 176 by omega)
  by_cases hsa : 0 < a ∧ a < 1
  · rw [small_value hsa.1 hsa.2]
    linarith [int_bound (by linarith [strict hsa.1 hsa.2]), regular_le hb (fun h => hab ⟨hsa.1, hsa.2, h⟩), regular_le hc (fun h => hac ⟨hsa.1, hsa.2, h⟩),
      Nat.cast_nonneg (α := ℝ) ⌊a⌋₊]
  by_cases hsb : 0 < b ∧ b < 1
  · rw [small_value hsb.1 hsb.2]
    linarith [int_bound (by linarith [strict hsb.1 hsb.2]), regular_le ha hsa, regular_le hc (fun h => hbc ⟨hsb.1, hsb.2, h⟩),
      Nat.cast_nonneg (α := ℝ) ⌊b⌋₊]
  by_cases hsc : 0 < c ∧ c < 1
  · rw [small_value hsc.1 hsc.2]
    linarith [int_bound (by linarith [strict hsc.1 hsc.2]), regular_le ha hsa, regular_le hb hsb,
      Nat.cast_nonneg (α := ℝ) ⌊c⌋₊]
  linarith [regular_le ha hsa, regular_le hb hsb, regular_le hc hsc]

end Tuza

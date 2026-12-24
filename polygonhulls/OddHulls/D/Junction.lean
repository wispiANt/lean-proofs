module

public import OddHulls.D.Fixed

/-! Masses of the two remaining edges at the moved junction of the special case. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open Chains (ang rad)
open EvenHulls (det dot)

/-- Up to sign, cosine and sine at multiples of `t`. -/
theorem even_half (n : ℤ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ C D : ℝ, cos (n * ang 5) = ε * C ∧ sin (n * ang 5) = ε * D ∧
    ((C = 1 ∧ D = 0) ∨ (C = 1 - 2 * si 5 ^ 2 ∧ D = sin (ang 5)) ∨ (C = si 5 ∧ D = co 5) ∨ (C = -si 5 ∧ D = co 5) ∨
      (C = -(1 - 2 * si 5 ^ 2) ∧ D = sin (ang 5))) := by
  have hπ : 5 * ang 5 = π := by rw [ang]; push_cast; ring
  have c2 : cos (2 * ang 5) = si 5 := by
    rw [show 2 * ang 5 = π / 2 - ang 5 / 2 by linarith, cos_pi_div_two_sub]; rfl
  refine ⟨(-1) ^ (n / 5), ?_, ?_⟩
  · rcases Int.even_or_odd (n / 5) with h | h
    · exact .inl h.neg_one_zpow
    · exact .inr h.neg_one_zpow
  refine ⟨cos ((n % 5 : ℤ) * ang 5), sin ((n % 5 : ℤ) * ang 5), ?_, ?_, ?_⟩
  · rw [← cos_add_int_mul_pi]; congr 1
    have : (n : ℝ) = (n % 5 : ℤ) + 5 * (n / 5 : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv n 5).symm
    rw [← hπ]; linear_combination (ang 5) * this
  · rw [← sin_add_int_mul_pi]; congr 1
    have : (n : ℝ) = (n % 5 : ℤ) + 5 * (n / 5 : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv n 5).symm
    rw [← hπ]; linear_combination (ang 5) * this
  have h0 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h0 with h | h | h | h | h <;> rw [h] <;> push_cast
  · exact .inl (by simp)
  · exact .inr (.inl (by rw [one_mul, cos5]; exact ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inl ⟨c2, sin25⟩))
  · refine .inr (.inr (.inr (.inl ?_)))
    rw [show 3 * ang 5 = π - 2 * ang 5 by linarith, cos_pi_sub, sin_pi_sub, c2, sin25]; exact ⟨rfl, rfl⟩
  · refine .inr (.inr (.inr (.inr ?_)))
    rw [show 4 * ang 5 = π - ang 5 by linarith, cos_pi_sub, sin_pi_sub, cos5]; exact ⟨rfl, rfl⟩

theorem dot_J (d τ n : ℤ) (hτ : τ = 1 ∨ τ = -1) : dot (nodeJ d τ) (unit ((d + τ * n : ℤ) * ang 5)) =
    0.35 * cos (n * ang 5) - 0.22 * sin (n * ang 5) := by
  have hπ : 5 * ang 5 = π := by rw [ang]; push_cast; ring
  have t2 : (τ : ℝ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hc : ∀ x : ℝ, cos (τ * x) = cos x := fun x => by rcases hτ with rfl | rfl <;> simp
  have hs : ∀ x : ℝ, sin (τ * x) = τ * sin x := fun x => by rcases hτ with rfl | rfl <;> simp
  have e : dot (nodeJ d τ) (unit ((d + τ * n : ℤ) * ang 5)) = 0.35 * dot (unit (d * ang 5)) (unit ((d + τ * n : ℤ) * ang 5)) -
      0.22 * τ * dot (unit (((d : ℝ) + 5 / 2) * ang 5)) (unit ((d + τ * n : ℤ) * ang 5)) := by simp [dot, nodeJ]; ring
  rw [e, dot_unit, dot_unit, show (d : ℝ) * ang 5 - (d + τ * n : ℤ) * ang 5 = -(τ * (n * ang 5)) by push_cast; ring, cos_neg, hc,
    show ((d : ℝ) + 5 / 2) * ang 5 - (d + τ * n : ℤ) * ang 5 = π / 2 - τ * (n * ang 5) by push_cast; linear_combination (1 / 2 : ℝ) * hπ,
    cos_pi_div_two_sub, hs]
  linear_combination (-0.22 * sin (n * ang 5)) * t2

/-- Half edge in direction `d - τ`. -/
theorem mass_one (d τ : ℤ) (hτ : τ = 1 ∨ τ = -1) :
    InPoly 5 (1 / 2) 0.09207 ((1 / 2 : ℝ) • unit ((d - τ : ℤ) * ang 5) - nodeJ d τ) := by
  intro j
  have t2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hc : ∀ x : ℝ, cos (τ * x) = cos x := fun x => by rcases hτ with rfl | rfl <;> simp
  set n := τ * (j + 1 - d) with hn
  have e0 : j + 1 = d + τ * n := by rw [hn, ← mul_assoc, t2]; ring
  have e1 : ((j : ℝ) + 1 / 2 + 1 / 2) * ang 5 = (d + τ * n : ℤ) * ang 5 := by rw [← e0]; push_cast; ring
  rw [e1, show dot ((1 / 2 : ℝ) • unit ((d - τ : ℤ) * ang 5) - nodeJ d τ) (unit ((d + τ * n : ℤ) * ang 5)) =
    1 / 2 * dot (unit ((d - τ : ℤ) * ang 5)) (unit ((d + τ * n : ℤ) * ang 5)) - dot (nodeJ d τ) (unit ((d + τ * n : ℤ) * ang 5)) by
      simp [dot]; ring, dot_J d τ n hτ, dot_unit,
    show ((d - τ : ℤ) : ℝ) * ang 5 - (d + τ * n : ℤ) * ang 5 = -(τ * (n * ang 5 + ang 5)) by push_cast; ring, cos_neg, hc, cos_add]
  obtain ⟨ε, hε, C, D, h1, h2, h3⟩ := even_half n
  have b1 := si_bd; have b2 := co_bd; have b3 := sin5_bd; have b4 := si_sq
  rw [h1, h2, cos5]
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hε with rfl | rfl <;> rw [b4] <;>
    nlinarith

/-- Half edge in direction `d + 5`. -/
theorem mass_two (d τ : ℤ) (hτ : τ = 1 ∨ τ = -1) :
    InPoly 5 (1 / 2) 0.89375 ((1 / 2 : ℝ) • unit ((d + 5 : ℤ) * ang 5) - nodeJ d τ) := by
  intro j
  have hπ : 5 * ang 5 = π := by rw [ang]; push_cast; ring
  have t2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hc : ∀ x : ℝ, cos (τ * x) = cos x := fun x => by rcases hτ with rfl | rfl <;> simp
  set n := τ * (j + 1 - d) with hn
  have e0 : j + 1 = d + τ * n := by rw [hn, ← mul_assoc, t2]; ring
  have e1 : ((j : ℝ) + 1 / 2 + 1 / 2) * ang 5 = (d + τ * n : ℤ) * ang 5 := by rw [← e0]; push_cast; ring
  rw [e1, show dot ((1 / 2 : ℝ) • unit ((d + 5 : ℤ) * ang 5) - nodeJ d τ) (unit ((d + τ * n : ℤ) * ang 5)) =
    1 / 2 * dot (unit ((d + 5 : ℤ) * ang 5)) (unit ((d + τ * n : ℤ) * ang 5)) - dot (nodeJ d τ) (unit ((d + τ * n : ℤ) * ang 5)) by
      simp [dot]; ring, dot_J d τ n hτ, dot_unit,
    show ((d + 5 : ℤ) : ℝ) * ang 5 - (d + τ * n : ℤ) * ang 5 = -(τ * (n * ang 5) - π) by push_cast; linear_combination hπ,
    cos_neg, cos_sub_pi, hc]
  obtain ⟨ε, hε, C, D, h1, h2, h3⟩ := even_half n
  have b1 := si_bd; have b2 := co_bd; have b3 := sin5_bd; have b4 := si_sq
  rw [h1, h2]
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hε with rfl | rfl <;> (try rw [b4]) <;>
    linarith

theorem lm_bd : 0.363271 ≤ leafMass 5 := by
  have b1 := si_bd; have b2 := co_bd
  rw [leafMass, le_div_iff₀ (by linarith)]; linarith
theorem lm_up : leafMass 5 + co 5 / 2 ≤ 838800 / 10 ^ 6 ∧ 0.838798 ≤ leafMass 5 + co 5 / 2 := by
  have b1 := si_bd; have b2 := co_bd
  have : leafMass 5 ≤ 0.3632715 := by rw [leafMass, div_le_iff₀ (by linarith)]; linarith
  have := lm_bd
  constructor <;> linarith
theorem fork_bd : 0.68819 ≤ (1 + si 5) / (2 * co 5) := by
  have b1 := si_bd; have b2 := co_bd
  rw [le_div_iff₀ (by linarith)]; linarith

end OddHulls.D

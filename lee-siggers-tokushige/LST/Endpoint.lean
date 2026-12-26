module

public import LST.MainStatement

@[expose] public section

open Finset
namespace LST
variable {n : ℕ} {A B : Family n}

theorem half_measure (A : Family n) : μ (1/2) A = A.card * (1/2 : ℝ)^n := by
  have e : (1:ℝ) - 1/2 = 1/2 := by norm_num
  unfold μ
  rw [e]
  calc
    _ = ∑ _a ∈ A, (1/2 : ℝ)^n := by
      refine sum_congr rfl fun a _ => ?_
      have ha : a.card ≤ n := by simpa using card_le_univ a
      rw [← pow_add, Nat.add_sub_of_le ha]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

@[simp] theorem mem_dual {b : Point n} : b ∈ dual A ↔ bᶜ ∉ A := by
  simp [dual]

theorem dual_sum (A : Family n) : μ (1/2) A + μ (1/2) (dual A) = 1 := by
  have h : (dual A).card = Aᶜ.card := by
    refine card_bij (fun b _ => bᶜ) (by simp) ?_ ?_
    · intro x _ y _ he
      simpa using congrArg (fun a : Point n => aᶜ) he
    · intro y hy
      exact ⟨yᶜ, by simpa using hy, compl_compl _⟩
  rw [half_measure, half_measure, h, ← add_mul, ← Nat.cast_add, card_add_card_compl]
  simp only [Point, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow]
  norm_num

theorem Cross.no_subset (h : Cross 1 A B) {a b : Point n}
    (ha : a ∈ A) (hb : b ∈ B) (hs : a ⊆ bᶜ) : False := by
  obtain ⟨i, hi⟩ := card_pos.mp (h a ha b hb)
  exact mem_compl.mp (hs (mem_inter.mp hi).1) (mem_inter.mp hi).2

theorem Cross.sub_dual (h : Cross 1 A B) : B ⊆ dual A :=
  fun _ hb => mem_dual.mpr fun ha => h.no_subset ha hb (Subset.refl _)

theorem increasing_of_dual (h : Cross 1 A (dual A)) : Increasing A := by
  intro a ha b hs
  by_contra hb
  exact h.no_subset ha (b := bᶜ) (by simpa) (by simpa)

theorem cross_dual (h : Increasing A) : Cross 1 A (dual A) := by
  intro a ha b hb
  apply card_pos.mpr
  by_contra e
  apply mem_dual.mp hb
  apply h a ha
  exact fun i hi => mem_compl.mpr fun hi' => e ⟨i, mem_inter.mpr ⟨hi, hi'⟩⟩

theorem endpoint : Half := by
  intro n A B h
  have hd := dual_sum A
  have hc := card_le_card h.sub_dual
  have hm : μ (1/2) B ≤ μ (1/2) (dual A) := by
    rw [half_measure, half_measure]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hn (C : Family n) : 0 ≤ μ (1/2) C := by rw [half_measure]; positivity
  have bound : μ (1/2) A * μ (1/2) B ≤ μ (1/2) A * μ (1/2) (dual A) :=
    mul_le_mul_of_nonneg_left hm (hn A)
  have sq := sq_nonneg (μ (1/2) A - 1/2)
  have e : μ (1/2) (dual A) = 1 - μ (1/2) A := by linarith
  rw [e] at bound
  refine ⟨by nlinarith, ?_, ?_⟩
  · intro eq
    have hx : μ (1/2) A = 1/2 := by nlinarith
    rw [hx] at eq
    have hy : μ (1/2) B = μ (1/2) (dual A) := by linarith
    rw [half_measure, half_measure] at hy
    have he : (B.card : ℝ) = (dual A).card := mul_right_cancel₀ (by positivity) hy
    have eb := eq_of_subset_of_card_le h.sub_dual (by exact_mod_cast he.ge)
    exact ⟨increasing_of_dual (eb ▸ h), hx, eb⟩
  · rintro ⟨_, hx, rfl⟩
    rw [e, hx]
    norm_num

theorem odd_half (r : ℕ) : G (1/2) 1 r = 1/2 := by
  unfold G H
  rw [add_comm 1, show (1:ℝ) - 1/2 = 1/2 by norm_num]
  calc
    _ = ∑ k ∈ range (r+1), ((2*r+1).choose k : ℝ) * (1/2 : ℝ)^(2*r+1) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := mem_range.mp hk; omega)]
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose_halfway, Nat.cast_pow,
        pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
      norm_num
end LST

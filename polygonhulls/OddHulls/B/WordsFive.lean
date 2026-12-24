module

public import OddHulls.B.Five
public import OddHulls.B.Stair

/-! `words_five`: explicit pentagon words give the value `five n`. Written with the help of a small script
that expands the two quadratic polynomials. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real
open Chains (ang rad)

/-- Value of `0 (1,0)^q₀ 1 … 4 (5,4)^q₄` with base `(5, 4)`, in terms of `φ = 2 cos t`. -/
theorem stair_five (q0 q1 q2 q3 q4 : ℕ) {φ : ℝ} (hφ : φ = 2 * cos (ang 5)) : stairValue 5 [q0, q1, q2, q3, q4] 5 4 = sin (ang 5) *
    (2*q0*q1 + q0*q2 + q0*q3 + 2*q0*q4 + 7*q0 + 2*q1*q2 + q1*q3 + q1*q4 + 10*q1 + 2*q2*q3 + q2*q4 + 10*q2 +
     2*q3*q4 + 7*q3 + 8*q4 + 25 +
     (q0*q1 + 3*q0*q2 + 3*q0*q3 + q0*q4 + 6*q0 + q1*q2 + 3*q1*q3 + 3*q1*q4 + 5*q1 + q2*q3 + 3*q2*q4 + 5*q2 +
     q3*q4 + 6*q3 + 4*q4 + 5) * φ) ∧
    stairValue 5 [q0, q1, q2, q3, q4, 0] 5 5 = sin (ang 5) *
    (2*q0*q1 + q0*q2 + q0*q3 + 2*q0*q4 + 7*q0 + 2*q1*q2 + q1*q3 + q1*q4 + 9*q1 + 2*q2*q3 + q2*q4 + 12*q2 +
     2*q3*q4 + 9*q3 + 7*q4 + 29 +
     (q0*q1 + 3*q0*q2 + 3*q0*q3 + q0*q4 + 6*q0 + q1*q2 + 3*q1*q3 + 3*q1*q4 + 7*q1 + q2*q3 + 3*q2*q4 + 6*q2 +
     q3*q4 + 7*q3 + 6*q4 + 7) * φ) := by
  obtain ⟨ψ, hS, hp, l1, l2, c1, r1, _, _, _, _, s2, s3, s4, s5, s6⟩ := five_values
  obtain rfl : φ = ψ := by rw [hφ, c1]; ring
  have hco : co 5 = φ * sin (ang 5) := by
    rw [← s2, co, ← sin_pi_div_two_sub, ← Chains.k_ang (le_refl 5)]; congr 1; push_cast; ring
  have htan : cell2 5 = 5 * rad 5 * sin (ang 5) := by
    rw [cell2, tan_ang (le_refl 5)]; push_cast; ring
  have h3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * hp
  constructor <;>
  · simp only [stairValue, spairs, ssum, stepC, xi, hco, htan, c1, r1, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    norm_num [s2, s3, s4, s5, s6]
    generalize sin (ang 5) = S
    ring_nf
    simp only [hp, h3]
    ring

theorem stair_five_small {φ : ℝ} (hφ : φ = 2 * cos (ang 5)) : stairValue 5 [0, 0] 3 3 = sin (ang 5) * (9 + 2 * φ) ∧
    stairValue 5 [0, 0, 0] 3 4 = sin (ang 5) * (10 + 5 * φ) ∧ stairValue 5 [0, 0, 0, 0] 3 3 = sin (ang 5) * (18 + 4 * φ) ∧
    stairValue 5 [0, 0, 0, 1] 5 5 = sin (ang 5) * (25 + 10 * φ) := by
  obtain ⟨ψ, hS, hp, l1, l2, c1, r1, _, _, _, _, s2, s3, s4, s5, s6⟩ := five_values
  obtain rfl : φ = ψ := by rw [hφ, c1]; ring
  have hco : co 5 = φ * sin (ang 5) := by
    rw [← s2, co, ← sin_pi_div_two_sub, ← Chains.k_ang (le_refl 5)]; congr 1; push_cast; ring
  have htan : cell2 5 = 5 * rad 5 * sin (ang 5) := by
    rw [cell2, tan_ang (le_refl 5)]; push_cast; ring
  have h3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [stairValue, spairs, ssum, stepC, xi, hco, htan, c1, r1, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    norm_num [s2, s3, s4, s5, s6]
    generalize sin (ang 5) = S
    ring_nf
    simp only [hp, h3]
    ring

theorem five_large (s e : ℕ) (h : 10 * s + e = 6 ∨ 8 ≤ 10 * s + e) (he : e < 10) :
    five (10 * s + e) = ((StarBound.T2 (10 * s + e)).1 + (StarBound.T2 (10 * s + e)).2 * (2 * cos (ang 5))) * sin (ang 5) := by
  have a5 : π / 5 = ang 5 := by simp [ang]
  have : 2 * π / 5 = 2 * ang 5 := by rw [← a5]; ring
  rw [five, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), this, a5,
    sin_two_mul]
  ring

theorem words_five : Target.words_five := by
  intro m hm
  have hk : 5 ≤ 5 := le_rfl
  have ho : Odd 5 := by decide
  have go : ∀ (Q : List ℕ) (a b : ℤ), Q ≠ [] → a % 2 = 1 → (b - (Q.length - 1)) % 2 = 0 → |a - b| ≤ 2 → a ≤ 6 →
      Q.length ≤ b + 1 → m = 2 * Q.sum + Q.length → five (m + 1) ≤ stairValue 5 Q a b → Reaches 5 m (five (m + 1)) :=
    fun Q a b h1 h2 h3 h4 h5 h6 h7 h8 => by
      obtain ⟨h, L, hL, hv⟩ := stair_reaches hk ho Q h1 h2 h3 h4 (by push_cast; omega) h6
      rw [← h7] at hL; exact ⟨h, L, hL, h8.trans hv⟩
  obtain ⟨x2, x3, x4, x6⟩ := stair_five_small rfl
  have a5 : π / 5 = ang 5 := by simp [ang]
  have a6 : 2 * π / 5 = 2 * ang 5 := by rw [← a5]; ring
  by_cases h3 : m = 2
  · subst h3
    refine go [0, 0] 3 3 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x2, five, a5, a6, sin_two_mul]; norm_num; exact le_of_eq (by ring)
  by_cases h4 : m = 3
  · subst h4
    refine go [0, 0, 0] 3 4 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x3, five, a5, a6, sin_two_mul]; norm_num; exact le_of_eq (by ring)
  by_cases h5 : m = 4
  · subst h5
    refine go [0, 0, 0, 0] 3 3 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x4, five, a5, a6, sin_two_mul]; norm_num; exact le_of_eq (by ring)
  by_cases h7 : m = 6
  · subst h7
    refine go [0, 0, 0, 1] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x6, five, a5, a6, sin_two_mul]; norm_num; exact le_of_eq (by ring)
  obtain ⟨s, e, he, hn⟩ : ∃ s e : ℕ, e < 10 ∧ m + 1 = 10 * s + e := ⟨(m + 1) / 10, (m + 1) % 10, by omega, by omega⟩
  interval_cases e
  · have t : StarBound.T2 (10 * s + 0) = (4 + 24 * (s : ℤ) + 15 * (s : ℤ) ^ 2, -3 + 2 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 0) % 10 = 0 by omega, show (10 * s + 0) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, Prod.mk.injEq]; omega
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s, s + 1, s, s + 1, s] 5 4 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 1) = (7 + 26 * (s : ℤ) + 15 * (s : ℤ) ^ 2, -4 + 8 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 1) % 10 = 1 by omega, show (10 * s + 1) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s, s + 1, s, s + 1, s, 0] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 2) = (8 + 30 * (s : ℤ) + 15 * (s : ℤ) ^ 2, -1 + 10 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 2) % 10 = 2 by omega, show (10 * s + 2) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s + 1, s, s + 1, s + 1, s] 5 4 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 3) = (17 + 32 * (s : ℤ) + 15 * (s : ℤ) ^ 2, -4 + 16 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 3) % 10 = 3 by omega, show (10 * s + 3) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s, s + 1, s + 1, s + 1, s, 0] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 4) = (17 + 36 * (s : ℤ) + 15 * (s : ℤ) ^ 2, 1 + 18 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 4) % 10 = 4 by omega, show (10 * s + 4) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s + 1, s + 1, s + 1, s + 1, s] 5 4 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 5) = (22 + 38 * (s : ℤ) + 15 * (s : ℤ) ^ 2, 1 + 24 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 5) % 10 = 5 by omega, show (10 * s + 5) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s + 1, s + 1, s + 1, s + 1, s, 0] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 6) = (25 + 42 * (s : ℤ) + 15 * (s : ℤ) ^ 2, 5 + 26 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 6) % 10 = 6 by omega, show (10 * s + 6) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    refine go [s, s, s, s, s] 5 4 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 7) = (29 + 44 * (s : ℤ) + 15 * (s : ℤ) ^ 2, 7 + 32 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 7) % 10 = 7 by omega, show (10 * s + 7) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    refine go [s, s, s, s, s, 0] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 8) = (35 + 48 * (s : ℤ) + 15 * (s : ℤ) ^ 2, 10 + 34 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 8) % 10 = 8 by omega, show (10 * s + 8) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    refine go [s, s + 1, s, s, s] 5 4 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : StarBound.T2 (10 * s + 9) = (41 + 50 * (s : ℤ) + 15 * (s : ℤ) ^ 2, 13 + 40 * (s : ℤ) + 20 * (s : ℤ) ^ 2) := by
      simp only [StarBound.T2, show (10 * s + 9) % 10 = 9 by omega, show (10 * s + 9) / 10 = s by omega]
      generalize (s : ℤ) ^ 2 = w; simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]; omega
    refine go [s, s, s + 1, s, s, 0] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, five_large _ _ (by omega) (by omega), t, (stair_five _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)

end OddHulls.B

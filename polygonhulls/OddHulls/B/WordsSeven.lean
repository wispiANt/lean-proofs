module

public import OddHulls.B.Stair

/-! `words_seven`: explicit heptagon words give the value `seven n`. Written with the help of a small script
that expands the two quadratic polynomials. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real
open Chains (ang rad)

/-- All constants at `k = 7` in terms of `u = 2 cos t`, `u³ = u² + 2u - 1`. -/
theorem seven_values {u : ℝ} (hu' : u = 2 * cos (ang 7)) : 0 < sin (ang 7) ∧ u ^ 3 = u ^ 2 + 2 * u - 1 ∧ cos (ang 7) = u / 2 ∧
    rad 7 = 2 + u - u ^ 2 ∧ co 7 = (u ^ 2 - 1) * sin (ang 7) ∧ si 7 = (u ^ 3 - 3 * u) / 2 ∧ sin (2 * ang 7) = u * sin (ang 7) ∧
    sin (3 * ang 7) = (u ^ 2 - 1) * sin (ang 7) ∧ sin (4 * ang 7) = (u ^ 2 - 1) * sin (ang 7) ∧
    sin (5 * ang 7) = u * sin (ang 7) ∧ sin (6 * ang 7) = sin (ang 7) ∧ sin (7 * ang 7) = 0 ∧
    sin (8 * ang 7) = -sin (ang 7) := by
  have hk : 5 ≤ 7 := by norm_num
  have hkt : (7 : ℝ) * ang 7 = π := by exact_mod_cast Chains.k_ang hk
  have hr := Chains.ang_facts hk
  have hr1 : 2 * rad 7 * cos (ang 7) = 1 := hr.2.2.2.2.2.2.2.2
  have hS : 0 < sin (ang 7) := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [pi_pos])
  have hc : cos (ang 7) = u / 2 := by rw [hu']; ring
  have s2 : sin (2 * ang 7) = u * sin (ang 7) := by rw [sin_two_mul, hc]; ring
  have sq := sin_sq_add_cos_sq (ang 7)
  have s3 : sin (3 * ang 7) = (u ^ 2 - 1) * sin (ang 7) := by
    rw [sin_three_mul]; rw [hc] at sq; linear_combination -4 * sin (ang 7) * sq
  have s4 : sin (4 * ang 7) = (u ^ 2 - 1) * sin (ang 7) := by
    rw [← s3, show 4 * ang 7 = π - 3 * ang 7 by linarith, sin_pi_sub]
  have s4' : sin (4 * ang 7) = (u ^ 3 - 2 * u) * sin (ang 7) := by
    rw [show 4 * ang 7 = 2 * (2 * ang 7) by ring, sin_two_mul, s2, cos_two_mul, hc]; ring
  have hu : u ^ 3 = u ^ 2 + 2 * u - 1 := by
    have : (u ^ 3 - 2 * u - (u ^ 2 - 1)) * sin (ang 7) = 0 := by linear_combination s4 - s4'
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hS.ne'
  refine ⟨hS, hu, hc, ?_, ?_, ?_, s2, s3, s4, ?_, ?_, ?_, ?_⟩
  · rw [hc] at hr1; linear_combination (2 + u - u ^ 2) * hr1 + rad 7 * hu
  · rw [← s3, co, ← sin_pi_div_two_sub]; congr 1; linarith
  · rw [si, ← cos_pi_div_two_sub, show π / 2 - ang 7 / 2 = 3 * ang 7 by linarith, cos_three_mul, hc]; ring
  · rw [← s2, show 5 * ang 7 = π - 2 * ang 7 by linarith, sin_pi_sub]
  · rw [show 6 * ang 7 = π - ang 7 by linarith, sin_pi_sub]
  · rw [hkt, sin_pi]
  · rw [show 8 * ang 7 = ang 7 + π by linarith, sin_add_pi]

/-- Value of `0 (1,0)^q₀ 1 … 6 (7,6)^q₆` with base `(7, 6)`, and with a last letter 7 and base `(7, 7)`. -/
theorem stair_seven (q0 q1 q2 q3 q4 q5 q6 : ℕ) {u : ℝ} (hu' : u = 2 * cos (ang 7)) :
    stairValue 7 [q0, q1, q2, q3, q4, q5, q6] 7 6 = sin (ang 7) *
    (2*q0*q1 - 3*q0*q3 - 3*q0*q4 + 2*q0*q6 + 3*q0 + 2*q1*q2 - 3*q1*q4 - 3*q1*q5 + 2*q2*q3 - 3*q2*q5 - 3*q2*q6 -
     7*q2 + 2*q3*q4 - 3*q3*q6 - 7*q3 + 2*q4*q5 + 2*q5*q6 + 3*q5 - 2*q6 - 34 +
     (q0*q1 + 2*q0*q2 + q0*q3 + q0*q4 + 2*q0*q5 + q0*q6 + 6*q0 + q1*q2 + 2*q1*q3 + q1*q4 + q1*q5 + 2*q1*q6 +
     5*q1 + q2*q3 + 2*q2*q4 + q2*q5 + q2*q6 + 4*q2 + q3*q4 + 2*q3*q5 + q3*q6 + 4*q3 + q4*q5 + 2*q4*q6 + 5*q4 +
     q5*q6 + 6*q5 + 4*q6 + 15) * u +
     (q0*q2 + 3*q0*q3 + 3*q0*q4 + q0*q5 + 4*q0 + q1*q3 + 3*q1*q4 + 3*q1*q5 + q1*q6 + 6*q1 + q2*q4 + 3*q2*q5 +
     3*q2*q6 + 9*q2 + q3*q5 + 3*q3*q6 + 9*q3 + q4*q6 + 6*q4 + 4*q5 + 6*q6 + 23) * u ^ 2) ∧
    stairValue 7 [q0, q1, q2, q3, q4, q5, q6, 0] 7 7 = sin (ang 7) *
    (2*q0*q1 - 3*q0*q3 - 3*q0*q4 + 2*q0*q6 + 3*q0 + 2*q1*q2 - 3*q1*q4 - 3*q1*q5 + 5*q1 + 2*q2*q3 - 3*q2*q5 -
     3*q2*q6 - 5*q2 + 2*q3*q4 - 3*q3*q6 - 12*q3 + 2*q4*q5 - 5*q4 + 2*q5*q6 + 5*q5 + 3*q6 - 46 +
     (q0*q1 + 2*q0*q2 + q0*q3 + q0*q4 + 2*q0*q5 + q0*q6 + 6*q0 + q1*q2 + 2*q1*q3 + q1*q4 + q1*q5 + 2*q1*q6 +
     7*q1 + q2*q3 + 2*q2*q4 + q2*q5 + q2*q6 + 5*q2 + q3*q4 + 2*q3*q5 + q3*q6 + 4*q3 + q4*q5 + 2*q4*q6 + 5*q4 +
     q5*q6 + 7*q5 + 6*q6 + 16) * u +
     (q0*q2 + 3*q0*q3 + 3*q0*q4 + q0*q5 + 4*q0 + q1*q3 + 3*q1*q4 + 3*q1*q5 + q1*q6 + 4*q1 + q2*q4 + 3*q2*q5 +
     3*q2*q6 + 9*q2 + q3*q5 + 3*q3*q6 + 12*q3 + q4*q6 + 9*q4 + 4*q5 + 4*q6 + 30) * u ^ 2) := by
  obtain ⟨hS, hu, c1, r1, hco, hsi, s2, s3, s4, s5, s6, s7, s8⟩ := seven_values hu'
  have hxi : xi 7 = sin (ang 7) * (1 - 2 * rad 7 * (u ^ 3 - 3 * u)) + 2 * (rad 7 ^ 2 * sin (ang 7) * (1 - u / 2)) := by
    rw [xi, ite_eq_right (by norm_num), div_eq_mul_one_div, inv_cos (by norm_num), hsi, c1]; ring
  have h4 : u ^ 4 = 3 * u ^ 2 + u - 1 := by linear_combination (u + 1) * hu
  have h5 : u ^ 5 = 4 * u ^ 2 + 5 * u - 3 := by linear_combination (u ^ 2 + u + 3) * hu
  constructor <;>
  · simp only [stairValue, spairs, ssum, stepC, hxi, hco, cell2,
      tan_ang (show 5 ≤ 7 by norm_num), c1, r1, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    norm_num [s2, s3, s4, s5, s6, s7, s8]
    generalize sin (ang 7) = S
    ring_nf
    simp only [hu, h4, h5]
    ring

theorem stair_seven_small {u : ℝ} (hu' : u = 2 * cos (ang 7)) :
    stairValue 7 [0, 0, 0] 5 4 = sin (ang 7) * (-4 + 7 * u + 6 * (u ^ 2 - 1)) ∧
    stairValue 7 [0, 0, 0, 0] 5 5 = sin (ang 7) * (-8 + 7 * u + 12 * (u ^ 2 - 1)) ∧
    stairValue 7 [0, 0, 0, 0, 0] 5 6 = sin (ang 7) * (-12 + 9 * u + 17 * (u ^ 2 - 1)) ∧
    stairValue 7 [0, 0, 0, 0, 0, 0] 5 5 = sin (ang 7) * (-13 + 11 * u + 21 * (u ^ 2 - 1)) ∧
    stairValue 7 [0, 0, 0, 0, 0, 1] 7 7 = sin (ang 7) * (-6 + 17 * u + 25 * (u ^ 2 - 1)) := by
  obtain ⟨hS, hu, c1, r1, hco, hsi, s2, s3, s4, s5, s6, s7, s8⟩ := seven_values hu'
  have hxi : xi 7 = sin (ang 7) * (1 - 2 * rad 7 * (u ^ 3 - 3 * u)) + 2 * (rad 7 ^ 2 * sin (ang 7) * (1 - u / 2)) := by
    rw [xi, ite_eq_right (by norm_num), div_eq_mul_one_div, inv_cos (by norm_num), hsi, c1]; ring
  have h4 : u ^ 4 = 3 * u ^ 2 + u - 1 := by linear_combination (u + 1) * hu
  have h5 : u ^ 5 = 4 * u ^ 2 + 5 * u - 3 := by linear_combination (u ^ 2 + u + 3) * hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [stairValue, spairs, ssum, stepC, hxi, hco, cell2,
      tan_ang (show 5 ≤ 7 by norm_num), c1, r1, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    norm_num [s2, s3, s4, s5, s6, s7, s8]
    generalize sin (ang 7) = S
    ring_nf
    simp only [hu, h4, h5]
    ring

theorem seven_eq (n : ℕ) : seven n = ((seven2 n).1 + (seven2 n).2.1 * (2 * cos (ang 7)) +
    (seven2 n).2.2 * ((2 * cos (ang 7)) ^ 2 - 1)) / 2 * sin (ang 7) := by
  obtain ⟨_, _, _, _, _, _, s2, s3, _⟩ := seven_values rfl
  have a7 : π / 7 = ang 7 := by simp [ang]
  rw [seven, show 2 * π / 7 = 2 * ang 7 by rw [← a7]; ring, show 3 * π / 7 = 3 * ang 7 by rw [← a7]; ring, a7, s2, s3]
  ring

/-- `n = 3`: the word `0 3`. -/
theorem seven_three : Reaches 7 2 (seven 3) := by
  obtain ⟨L, hL, hv⟩ := path_polygon (k := 7) (m := 2) (h := letter [0, 3]) (a := 5) (b := 5) (by norm_num) (by decide) (by norm_num)
    (by decide) (fun i j hij hj => by interval_cases j <;> interval_cases i <;> decide) (by decide) (by decide) (by decide)
    (by decide)
  refine ⟨_, L, hL, le_trans (le_of_eq ?_) hv⟩
  have e := pathValue_list 7 [0, 3] 5 5
  rw [show ([0, 3] : List ℤ).length = 2 from rfl] at e
  rw [seven_eq, show seven2 3 = (4, 12, 2) from rfl, e, show lfalls [0, 3] = 0 from by decide]
  generalize hu' : 2 * cos (ang 7) = u
  replace hu' := hu'.symm
  obtain ⟨hS, hu, c1, r1, hco, hsi, s2, s3, s4, s5, s6, s7, s8⟩ := seven_values hu'
  have hxi : xi 7 = sin (ang 7) * (1 - 2 * rad 7 * (u ^ 3 - 3 * u)) + 2 * (rad 7 ^ 2 * sin (ang 7) * (1 - u / 2)) := by
    rw [xi, ite_eq_right (by norm_num), div_eq_mul_one_div, inv_cos (by norm_num), hsi, c1]; ring
  have h4 : u ^ 4 = 3 * u ^ 2 + u - 1 := by linear_combination (u + 1) * hu
  have h5 : u ^ 5 = 4 * u ^ 2 + 5 * u - 3 := by linear_combination (u ^ 2 + u + 3) * hu
  simp only [lpairs, stepC, hco, cell2, tan_ang (show 5 ≤ 7 by norm_num), c1, r1, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  norm_num [s2, s3, s4, s5, s6, s7, s8]
  generalize sin (ang 7) = S
  ring_nf
  simp only [hu, h4, h5]
  ring

theorem words_seven : Target.words_seven := by
  intro m hm
  have hk : 5 ≤ 7 := by norm_num
  have ho : Odd 7 := by decide
  have go : ∀ (Q : List ℕ) (a b : ℤ), Q ≠ [] → a % 2 = 1 → (b - (Q.length - 1)) % 2 = 0 → |a - b| ≤ 2 → a ≤ 8 →
      Q.length ≤ b + 1 → m = 2 * Q.sum + Q.length → seven (m + 1) ≤ stairValue 7 Q a b → Reaches 7 m (seven (m + 1)) :=
    fun Q a b h1 h2 h3 h4 h5 h6 h7 h8 => by
      obtain ⟨h, L, hL, hv⟩ := stair_reaches hk ho Q h1 h2 h3 h4 (by push_cast; omega) h6
      rw [← h7] at hL; exact ⟨h, L, hL, h8.trans hv⟩
  by_cases h2 : m = 2
  · subst h2; exact seven_three
  obtain ⟨x3, x4, x5, x6, x8⟩ := stair_seven_small rfl
  by_cases h3 : m = 3
  · subst h3
    refine go [0, 0, 0] 5 4 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x3, seven_eq, show seven2 (3 + 1) = (-8, 14, 12) from rfl]; push_cast; exact le_of_eq (by ring)
  by_cases h4 : m = 4
  · subst h4
    refine go [0, 0, 0, 0] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x4, seven_eq, show seven2 (4 + 1) = (-16, 14, 24) from rfl]; push_cast; exact le_of_eq (by ring)
  by_cases h5 : m = 5
  · subst h5
    refine go [0, 0, 0, 0, 0] 5 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x5, seven_eq, show seven2 (5 + 1) = (-24, 18, 34) from rfl]; push_cast; exact le_of_eq (by ring)
  by_cases h6 : m = 6
  · subst h6
    refine go [0, 0, 0, 0, 0, 0] 5 5 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x6, seven_eq, show seven2 (6 + 1) = (-26, 22, 42) from rfl]; push_cast; exact le_of_eq (by ring)
  by_cases h8 : m = 8
  · subst h8
    refine go [0, 0, 0, 0, 0, 1] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) ?_
    rw [x8, seven_eq, show seven2 (8 + 1) = (-12, 34, 50) from rfl]; push_cast; exact le_of_eq (by ring)
  obtain ⟨s, e, he, hn⟩ : ∃ s e : ℕ, e < 14 ∧ m + 1 = 14 * s + e := ⟨(m + 1) / 14, (m + 1) % 14, by omega, by omega⟩
  interval_cases e
  · have t : seven2 (14 * s + 0) = (-50 + 20 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 10 + 4 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 14 + 24 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 0) % 14 = 0 by omega,
        show (14 * s + 0) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s, s + 1, s, s + 1, s, s + 1, s] 7 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 1) = (-66 + 32 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 6 + 16 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 26 + 28 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 1) % 14 = 1 by omega,
        show (14 * s + 1) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s, s + 1, s, s + 1, s, s + 1, s, 0] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 2) = (-50 + 32 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 12 + 20 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 20 + 40 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 2) % 14 = 2 by omega,
        show (14 * s + 2) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s + 1, s, s + 1, s + 1, s, s + 1, s] 7 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 3) = (-56 + 44 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 6 + 32 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 32 + 44 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 3) % 14 = 3 by omega,
        show (14 * s + 3) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s, s + 1, s + 1, s, s + 1, s + 1, s, 0] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 4) = (-34 + 44 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 16 + 36 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 22 + 56 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 4) % 14 = 4 by omega,
        show (14 * s + 4) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s + 1, s + 1, s, s + 1, s + 1, s + 1, s] 7 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 5) = (-56 + 56 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 10 + 48 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 44 + 60 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 5) % 14 = 5 by omega,
        show (14 * s + 5) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s, s + 1, s + 1, s + 1, s + 1, s + 1, s, 0] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 6) = (-30 + 56 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 22 + 52 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 34 + 72 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 6) % 14 = 6 by omega,
        show (14 * s + 6) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s + 1, s + 1, s + 1, s + 1, s + 1, s + 1, s] 7 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 7) = (-46 + 68 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 20 + 64 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 52 + 76 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 7) % 14 = 7 by omega,
        show (14 * s + 7) / 14 = s by omega]; rfl
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine go [s + 1, s + 1, s + 1, s + 1, s + 1, s + 1, s, 0] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 8) = (-22 + 68 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 30 + 68 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 46 + 88 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 8) % 14 = 8 by omega,
        show (14 * s + 8) / 14 = s by omega]; rfl
    refine go [s, s, s, s, s, s, s] 7 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 9) = (-32 + 80 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 32 + 80 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 60 + 92 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 9) % 14 = 9 by omega,
        show (14 * s + 9) / 14 = s by omega]; rfl
    refine go [s, s, s, s, s, s, s, 0] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 10) = (-18 + 80 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 38 + 84 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 64 + 104 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 10) % 14 = 10 by omega,
        show (14 * s + 10) / 14 = s by omega]; rfl
    refine go [s, s, s, s + 1, s, s, s] 7 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 11) = (-32 + 92 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 40 + 96 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 84 + 108 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 11) % 14 = 11 by omega,
        show (14 * s + 11) / 14 = s by omega]; rfl
    refine go [s, s, s, s + 1, s, s, s, 0] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 12) = (2 + 92 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 52 + 100 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 76 + 120 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 12) % 14 = 12 by omega,
        show (14 * s + 12) / 14 = s by omega]; rfl
    refine go [s, s + 1, s, s, s + 1, s, s] 7 6 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).1]
    push_cast; exact le_of_eq (by ring)
  · have t : seven2 (14 * s + 13) = (-14 + 104 * (s : ℤ) + 42 * (s : ℤ) ^ 2, 56 + 112 * (s : ℤ) + 56 * (s : ℤ) ^ 2, 98 + 124 * (s : ℤ) + 56 * (s : ℤ) ^ 2) := by
      rw [seven2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show (14 * s + 13) % 14 = 13 by omega,
        show (14 * s + 13) / 14 = s by omega]; rfl
    refine go [s, s, s + 1, s, s + 1, s, s, 0] 7 7 (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; omega) ?_
    rw [hn, seven_eq, t, (stair_seven _ _ _ _ _ _ _ rfl).2]
    push_cast; exact le_of_eq (by ring)

end OddHulls.B

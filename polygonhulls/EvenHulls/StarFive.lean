module

public import EvenHulls.TriangleTemplate

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Five
open Real

lemma cos_fifth : 0.809 ≤ cos (π/5) ∧ cos (π/5) ≤ 0.80902 := by
  rw [cos_pi_div_five]
  have h : 2.236 < √5 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h' : √5 < 2.23607 := (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  constructor <;> linarith

lemma sin_fifth : 0.58777 ≤ sin (π/5) := by
  apply le_of_sq_le_sq _ (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))
  linarith only [sin_sq_add_cos_sq (π/5),
    pow_le_pow_left₀ (by linarith [cos_fifth.1] : 0 ≤ cos (π/5)) cos_fifth.2 2]

lemma cos_two_fifths : 0.30896 ≤ cos (2*(π/5)) := by
  rw [cos_two_mul]
  linarith only [pow_le_pow_left₀ (by norm_num) cos_fifth.1 2]

lemma sin_two_fifths : 0.951 ≤ sin (2*(π/5)) ∧ sin (2*(π/5)) ≤ 0.9511 := by
  constructor
  · rw [sin_two_mul]
    linarith only [mul_le_mul sin_fifth cos_fifth.1 (by norm_num) (by linarith [sin_fifth])]
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [sin_sq_add_cos_sq (2*(π/5)), pow_le_pow_left₀ (by norm_num) cos_two_fifths 2]

lemma radius_five : 0.5257 ≤ radius 5 ∧ radius 5 ≤ 0.5258 := by
  have h : alpha 5 = π/2 - 2*(π/5) := by unfold alpha; push_cast; ring
  unfold radius
  rw [h,cos_pi_div_two_sub]
  have hp : 0 < 2 * sin (2*(π/5)) := by linarith [sin_two_fifths.1]
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [sin_two_fifths.1,sin_two_fifths.2]

lemma proj_lo : 0.5257 * 0.30896 ≤ radius 5 * cos (2*(π/5)) :=
  mul_le_mul radius_five.1 cos_two_fifths (by norm_num) (by linarith [radius_five.1])

lemma proj_mid : 0.5257 * 0.809 ≤ radius 5 * cos (π/5) :=
  mul_le_mul radius_five.1 cos_fifth.1 (by norm_num) (by linarith [radius_five.1])

lemma sqrt_mul : √3 * radius 5 ≤ 1.73206 * 0.5258 :=
  mul_le_mul Six.root_bounds.2.le radius_five.2 (by linarith [radius_five.1]) (by norm_num)

lemma pair_formula (a b : Fin 5 → ℕ) : pairScore a b =
    (((a 0:ℝ)*(b 1+(b 4:ℝ)) + (a 1:ℝ)*(b 0+(b 2:ℝ)) + (a 2:ℝ)*(b 1+(b 3:ℝ)) +
      (a 3:ℝ)*(b 2+(b 4:ℝ)) + (a 4:ℝ)*(b 3+(b 0:ℝ))) * sin (π/5) +
     ((a 0:ℝ)*(b 2+(b 3:ℝ)) + (a 1:ℝ)*(b 3+(b 4:ℝ)) + (a 2:ℝ)*(b 4+(b 0:ℝ)) +
      (a 3:ℝ)*(b 0+(b 1:ℝ)) + (a 4:ℝ)*(b 1+(b 2:ℝ))) * sin (2*(π/5))) / 4 := by
  norm_num [pairScore, Fin.sum_univ_succ]
  rw [show 3*(π/5) = π-2*(π/5) by ring, show 4*(π/5) = π-π/5 by ring,
    sin_pi_sub, sin_pi_sub, abs_of_nonneg (by linarith [sin_fifth] : 0 ≤ sin (π/5)),
    abs_of_nonneg (by linarith [sin_two_fifths.1] : 0 ≤ sin (2*(π/5)))]
  ring

lemma proj_formula (a : Fin 5 → ℕ) : projection a =
    ((a 0:ℝ)+a 4)*radius 5*cos (2*(π/5)) + ((a 1:ℝ)+a 3)*radius 5*cos (π/5) +
    (a 2:ℝ)*radius 5 := by
  norm_num [projection, Fin.sum_univ_succ, -cos_pi_div_five]
  have h : alpha 5 = π/10 := by unfold alpha; push_cast; ring
  rw [show 9*alpha 5 = π-alpha 5 by rw [h]; ring,
      show 7*alpha 5 = π-3*alpha 5 by rw [h]; ring, sin_pi_sub, sin_pi_sub,
      show 5*alpha 5 = π/2 by rw [h]; ring, sin_pi_div_two,
      show 3*alpha 5 = π/2-π/5 by rw [h]; ring, sin_pi_div_two_sub,
      show alpha 5 = π/2-2*(π/5) by rw [h]; ring, sin_pi_div_two_sub]
  ring

def block : Fin 5 → ℕ := ![1,1,1,1,1]

lemma score_eq (c : Fin 5 → ℕ) : score 5 c = pairScore c c + projection c := rfl

lemma block_lead : 0 ≤ lead block := by
  norm_num [lead, pair_formula, block]
  linarith only [sin_fifth, sin_two_fifths.1, Six.root_bounds.2]

lemma cert0 : ∃ c : Fin 5 → ℕ, (∑ i, c i) = 0 ∧
    0 ≤ polynomial block c 0 1 ∧ polynomial block c 0 1 ≤ polynomial block c 0 2 := by
  refine ⟨![0,0,0,0,0], by decide, ?_, ?_⟩
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      proj_formula, block, -cos_pi_div_five]
    linarith only [sin_fifth, sin_two_fifths.1, proj_lo, proj_mid, radius_five.1,
      Six.root_bounds.2, sqrt_mul]

lemma cert1 : ∃ c : Fin 5 → ℕ, (∑ i, c i) = 1 ∧
    0 ≤ polynomial block c 1 1 ∧ polynomial block c 1 1 ≤ polynomial block c 1 2 := by
  refine ⟨![0,0,1,0,0], by decide, ?_, ?_⟩
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      proj_formula, block, -cos_pi_div_five]
    linarith only [sin_fifth, sin_two_fifths.1, proj_lo, proj_mid, radius_five.1,
      Six.root_bounds.2, sqrt_mul]

lemma cert2 : ∃ c : Fin 5 → ℕ, (∑ i, c i) = 2 ∧
    0 ≤ polynomial block c 2 1 ∧ polynomial block c 2 1 ≤ polynomial block c 2 2 := by
  refine ⟨![0,1,0,1,0], by decide, ?_, ?_⟩
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      proj_formula, block, -cos_pi_div_five]
    linarith only [sin_fifth, sin_two_fifths.1, proj_lo, proj_mid, radius_five.1,
      Six.root_bounds.2, sqrt_mul]

lemma cert3 : ∃ c : Fin 5 → ℕ, (∑ i, c i) = 3 ∧
    0 ≤ polynomial block c 3 1 ∧ polynomial block c 3 1 ≤ polynomial block c 3 2 := by
  refine ⟨![0,1,1,1,0], by decide, ?_, ?_⟩
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      proj_formula, block, -cos_pi_div_five]
    linarith only [sin_fifth, sin_two_fifths.1, proj_lo, proj_mid, radius_five.1,
      Six.root_bounds.2, sqrt_mul]

lemma cert4 : ∃ c : Fin 5 → ℕ, (∑ i, c i) = 4 ∧
    0 ≤ polynomial block c 4 1 ∧ polynomial block c 4 1 ≤ polynomial block c 4 2 := by
  refine ⟨![1,1,1,1,0], by decide, ?_, ?_⟩
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      proj_formula, block, -cos_pi_div_five]
    linarith only [sin_fifth, sin_two_fifths.1, proj_lo, proj_mid, radius_five.1,
      Six.root_bounds.2, sqrt_mul]

theorem certificate : BlockCertificate 5 := by
  refine ⟨block, by decide, block_lead, ?_⟩
  intro r hr
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4

end EvenHulls.Triangle.Five

namespace EvenHulls.Triangle

theorem comparison_five {s : ℕ} (hs : 5 ≤ s) : Comparison 5 s :=
  block_bound hs Five.certificate

end EvenHulls.Triangle

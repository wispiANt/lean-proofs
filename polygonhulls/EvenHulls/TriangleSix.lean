module

public import EvenHulls.TriangleBlock

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Six
open Real

lemma root_bounds : 1.73205 < √3 ∧ √3 < 1.73206 := by
  constructor
  · exact (lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

lemma radius_six : 0 ≤ radius 6 ∧ radius 6 ≤ 0.51765 := by
  have ha : alpha 6 = π/4 - π/6 := by unfold alpha; push_cast; ring
  have hc : 0.96592 ≤ cos (alpha 6) := by
    rw [ha, cos_sub, cos_pi_div_four, cos_pi_div_six, sin_pi_div_four, sin_pi_div_six]
    have h₂ : 1.41421 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
    nlinarith only [h₂, root_bounds.1, mul_le_mul h₂.le root_bounds.1.le (by norm_num) (by positivity)]
  unfold radius
  constructor
  · exact div_nonneg (by norm_num) (by linarith)
  rw [div_le_iff₀ (by linarith : 0 < 2*cos (alpha 6))]
  linarith

def ps (i j : Fin 6) : ℝ := |sin (((j.val : ℝ) - i.val) * (π / 6))|
def pr (i : Fin 6) : ℝ := radius 6 * sin ((2 * (i.val : ℝ) + 1) * alpha 6)

lemma ps_comm (i j : Fin 6) : ps i j = ps j i := by
  unfold ps
  rw [← neg_sub (j.val:ℝ), neg_mul, sin_neg, abs_neg]

lemma ps_self (i : Fin 6) : ps i i = 0 := by simp [ps]

lemma pr_identity (i : Fin 6) :
    pr i = (sin (i.val * (π / 6)) + cos (i.val * (π / 6)) * (2-√3))/2 := by
  have ha : alpha 6 = π/4 - π/6 := by unfold alpha; push_cast; ring
  have hc : 0 < cos (alpha 6) := by
    rw [ha, cos_sub, cos_pi_div_four, cos_pi_div_six, sin_pi_div_four, sin_pi_div_six]
    positivity
  have hs : sin (alpha 6) = cos (alpha 6) * (2-√3) := by
    rw [ha, cos_sub, sin_sub, cos_pi_div_four, cos_pi_div_six, sin_pi_div_four, sin_pi_div_six]
    linarith only [congrArg (fun t : ℝ => t * √2) (sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]
  unfold pr radius
  rw [show (2 * (i.val : ℝ) + 1) * alpha 6 = i.val * (π / 6) + alpha 6 by rw [ha]; ring,
    sin_add, hs]
  field_simp
def kernel (x : ℝ) := |sin (x * (π/6))|

lemma kernel_neg (x : ℝ) : kernel (-x) = kernel x := by
  simp [kernel]

lemma k₀ : kernel 0 = 0 := by simp [kernel]
lemma k₁ : kernel 1 = 1/2 := by
  simp [kernel, sin_pi_div_six]
lemma k₂ : kernel 2 = √3/2 := by
  unfold kernel
  rw [show 2 * (π/6) = π/3 by ring, sin_pi_div_three, abs_of_nonneg (by positivity)]
lemma k₃ : kernel 3 = 1 := by
  unfold kernel
  rw [show 3 * (π/6) = π/2 by ring, sin_pi_div_two, abs_one]
lemma k₄ : kernel 4 = √3/2 := by
  unfold kernel
  rw [show 4 * (π/6) = π-π/3 by ring, sin_pi_sub, sin_pi_div_three, abs_of_nonneg (by positivity)]
lemma k₅ : kernel 5 = 1/2 := by
  unfold kernel
  rw [show 5 * (π/6) = π-π/6 by ring, sin_pi_sub, sin_pi_div_six, abs_of_nonneg (by positivity)]

lemma pair_formula (a b : Fin 6 → ℕ) : pairScore a b =
    ((a 0:ℝ) * (b 1 * (1/2) + b 2 * (√3/2) + b 3 * 1 + b 4 * (√3/2) + b 5 * (1/2)) +
     (a 1:ℝ) * (b 0 * (1/2) + b 2 * (1/2) + b 3 * (√3/2) + b 4 * 1 + b 5 * (√3/2)) +
     (a 2:ℝ) * (b 0 * (√3/2) + b 1 * (1/2) + b 3 * (1/2) + b 4 * (√3/2) + b 5 * 1) +
     (a 3:ℝ) * (b 0 * 1 + b 1 * (√3/2) + b 2 * (1/2) + b 4 * (1/2) + b 5 * (√3/2)) +
     (a 4:ℝ) * (b 0 * (√3/2) + b 1 * 1 + b 2 * (√3/2) + b 3 * (1/2) + b 5 * (1/2)) +
     (a 5:ℝ) * (b 0 * (1/2) + b 1 * (√3/2) + b 2 * 1 + b 3 * (√3/2) + b 4 * (1/2)))/4 := by
  change (∑ i, ∑ j, (a i : ℝ) * b j * kernel ((j.val : ℝ) - i.val)) / 4 = _
  norm_num [Fin.sum_univ_succ, kernel_neg, k₀, k₁, k₂, k₃, k₄, k₅]
  ring

lemma projection_formula (a : Fin 6 → ℕ) : projection a =
    ((a 0:ℝ) + a 5) * (2-√3)/2 + ((a 1:ℝ) + a 4) * (√3-1)/2 + ((a 2:ℝ) + a 3)/2 := by
  have h : projection a = ∑ i, (a i:ℝ) * pr i := by simp [projection, pr, mul_assoc]
  rw [h]
  norm_num [Fin.sum_univ_succ, pr_identity]
  rw [show 2 * (π/6) = π/3 by ring, show 3 * (π/6) = π/2 by ring,
    show 4 * (π/6) = π-π/3 by ring, show 5 * (π/6) = π-π/6 by ring,
    sin_pi_sub, cos_pi_sub, sin_pi_sub, cos_pi_sub, sin_pi_div_two, cos_pi_div_two,
    sin_pi_div_six, cos_pi_div_six, sin_pi_div_three, cos_pi_div_three]
  linarith only [congrArg (fun t : ℝ => t*((a 1:ℝ) - a 5))
    (sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

lemma sqrt_mul : √3 * radius 6 ≤ 1.73206 * 0.51765 :=
  mul_le_mul root_bounds.2.le radius_six.2 radius_six.1 (by norm_num)

def block : Fin 6 → ℕ := ![0,1,1,1,1,1]

lemma score_eq (c : Fin 6 → ℕ) : score 6 c = pairScore c c + projection c := rfl

lemma block_lead : 0 ≤ lead block := by
  norm_num [lead, pair_formula, block]
  linarith only [root_bounds.1, root_bounds.2]

lemma cert0 : ∃ c : Fin 6 → ℕ, (∑ i, c i) = 0 ∧
    0 ≤ polynomial block c 0 1 ∧ polynomial block c 0 1 ≤ polynomial block c 0 2 := by
  refine ⟨![0,0,0,0,0,0], ?_, ?_, ?_⟩
  · decide
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      projection_formula, block]
    linarith only [root_bounds.1, root_bounds.2, sqrt_mul]

lemma cert1 : ∃ c : Fin 6 → ℕ, (∑ i, c i) = 1 ∧
    0 ≤ polynomial block c 1 1 ∧ polynomial block c 1 1 ≤ polynomial block c 1 2 := by
  refine ⟨![0,1,0,0,0,0], ?_, ?_, ?_⟩
  · decide
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      projection_formula, block]
    linarith only [root_bounds.1, root_bounds.2, sqrt_mul]

lemma cert2 : ∃ c : Fin 6 → ℕ, (∑ i, c i) = 2 ∧
    0 ≤ polynomial block c 2 1 ∧ polynomial block c 2 1 ≤ polynomial block c 2 2 := by
  refine ⟨![0,1,0,1,0,0], ?_, ?_, ?_⟩
  · decide
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      projection_formula, block]
    linarith only [root_bounds.1, root_bounds.2, sqrt_mul]

lemma cert3 : ∃ c : Fin 6 → ℕ, (∑ i, c i) = 3 ∧
    0 ≤ polynomial block c 3 1 ∧ polynomial block c 3 1 ≤ polynomial block c 3 2 := by
  refine ⟨![0,1,1,0,1,0], ?_, ?_, ?_⟩
  · decide
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      projection_formula, block]
    linarith only [root_bounds.1, root_bounds.2, sqrt_mul]

lemma cert4 : ∃ c : Fin 6 → ℕ, (∑ i, c i) = 4 ∧
    0 ≤ polynomial block c 4 1 ∧ polynomial block c 4 1 ≤ polynomial block c 4 2 := by
  refine ⟨![0,1,1,1,0,1], ?_, ?_, ?_⟩
  · decide
  all_goals
    norm_num [polynomial, lead, slope, constantTerm, base, score_eq, pair_formula,
      projection_formula, block]
    linarith only [root_bounds.1, root_bounds.2, sqrt_mul]

theorem certificate : BlockCertificate 6 := by
  refine ⟨block, by decide, block_lead, ?_⟩
  intro r hr
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4

theorem dodecagon_bound {s : ℕ} (hs : 5 ≤ s) :
    ∃ t ∈ scores 6 s, √3*((s:ℝ)^2/12 + radius 6*s) ≤ base 6*s + t :=
  block_bound hs certificate

end EvenHulls.Triangle.Six

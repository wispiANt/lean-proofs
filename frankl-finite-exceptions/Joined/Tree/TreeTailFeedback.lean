module

public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- The terms of the tree bound have the feedback form needed for the
finite negative-rank induction once the rejection density is small. -/
theorem tree_tail_feedback (μ G J q r M K k δ C E c : ℝ) (hc : 0 < c)
    (hG : 0 ≤ G) (hq : 0 < q) (hr : 0 < r) (hK : 0 < K)
    (hJ : J ≤ q) (hr₁ : 1 ≤ r) (hM : 0 ≤ M) (hMk : 2*M ≤ k) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hwidth : M^2/K ≤ 1)
    (hsmall : E*δ^c ≤ 160/q^(J-1))
    (htree : μ+G/3 ≤ C*(M^2/K)+J/q+1/r+M*(160*(δ/q^(J-1))+E*δ^(1+c))) :
    μ ≤ C+2+(160/q^(J-1))*k*δ := by
  have hpos : 0 < q^(J-1) := Real.rpow_pos_of_pos hq _
  have hc₁ : 0 ≤ (160/q^(J-1)) := by positivity
  have hcut : E*δ^(1+c) = E*δ^c*δ := by
    by_cases h : δ = 0
    · simp [h,Real.zero_rpow (show 1+c ≠ 0 by linarith)]
    · rw [Real.rpow_add (lt_of_le_of_ne hδ (Ne.symm h)),Real.rpow_one]
      ring
  have hs : E*δ^(1+c) ≤ (160/q^(J-1))*δ := by
    rw [hcut]
    exact mul_le_mul_of_nonneg_right hsmall hδ
  have ht : M*(160*(δ/q^(J-1))+E*δ^(1+c)) ≤ (160/q^(J-1))*k*δ := calc
    _ ≤ M*(160*(δ/q^(J-1))+(160/q^(J-1))*δ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hM
    _ = (160/q^(J-1))*(2*M)*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMk hc₁) hδ
  nlinarith only [htree,ht,mul_le_mul_of_nonneg_left hwidth hC,
    (div_le_one hq).mpr hJ,(div_le_one hr).mpr hr₁,hG]

/-- The coefficient 160 from the branch sum is small enough for the
rejection induction with the paper's choice J = 3p+20. -/
theorem tree_tail_feedback_absorbs (p q : ℕ) (hq : 16 ≤ q) :
    4*(160/(q : ℝ)^(3*p+19 : ℕ))*(16*(q : ℝ))^p ≤ 1/4 := by
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hp : (16*(q : ℝ))^p ≤ (q : ℝ)^(2*p) := by
    rw [pow_mul,pow_two]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hq' hq₀.le) _
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have ht : (2560 : ℝ) ≤ (q : ℝ)^(p+19 : ℕ) := calc
    _ ≤ (16 : ℝ)^19 := by norm_num
    _ ≤ (q : ℝ)^19 := pow_le_pow_left₀ (by norm_num) hq' _
    _ ≤ _ := pow_le_pow_right₀ hq₁ (by omega)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  rw [show (3*p+19 : ℕ) = 2*p+(p+19) by omega, pow_add]
  have hden : 0 < (q : ℝ)^(2*p)*(q : ℝ)^(p+19) := by positivity
  rw [show 4*(160/((q : ℝ)^(2*p)*(q : ℝ)^(p+19)))*(16*(q : ℝ))^p*4 =
      2560*((16*(q : ℝ))^p)/((q : ℝ)^(2*p)*(q : ℝ)^(p+19)) by ring]
  apply (div_le_one hden).mpr
  calc
    _ ≤ 2560*(q : ℝ)^(2*p) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = (q : ℝ)^(2*p)*2560 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

end WindowTree

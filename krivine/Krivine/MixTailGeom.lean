module
public import Krivine.CertAll

@[expose] public section
noncomputable section
namespace Krivine.Mix

def tailTerm (t : ℝ) (j : ℕ) : ℝ :=
  B t (2*(j+20)+1) * (441/500)^(2*(j+20)+1)

def geoCost (a q : ℝ) : ℝ := a * (q * (441/500)) ^ 41 * (1-(q*(441/500))^2)⁻¹

lemma geo (a q : ℝ) (h : (q * (441/500))^2 < 1) :
    HasSum (fun j : ℕ => a * q ^ (2*(j+20)+1) * (441/500) ^ (2*(j+20)+1))
      (geoCost a q) := by
  unfold geoCost
  convert (hasSum_geometric_of_lt_one (sq_nonneg _) h).mul_left
    (a * (q * (441/500))^41) using 1
  funext j
  simp only [mul_assoc, ← mul_pow, ← pow_mul, ← pow_add, show 2*(j+20)+1 = 41+2*j by omega]

set_option maxHeartbeats 800000 in
lemma tail_cost (t : ℝ) :
    ∃ u : ℝ, HasSum (tailTerm t) u ∧ u < 32/1000 := by
  by_cases h : t < 9/10
  · refine ⟨geoCost (10*(29/20)*(23/10)/41) (1/(992/1000)), ?_, by norm_num [geoCost]⟩
    unfold tailTerm B
    simp only [h, ↓reduceIte]
    exact geo _ _ (by norm_num)
  · refine ⟨geoCost (500/(1138/1000)) (1/(1138/1000)), ?_, by norm_num [geoCost]⟩
    unfold tailTerm B
    simp only [h, ↓reduceIte]
    exact geo _ _ (by norm_num)

lemma B_nonneg (t : ℝ) (k : ℕ) : 0 ≤ B t k := by
  unfold B
  split <;> positivity

end Krivine.Mix

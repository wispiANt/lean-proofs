module

public import Joined.WindowMerge.ForwardBernoulli
public import Joined.WindowMerge.PoolTranslation

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace WindowMerge

noncomputable section

/-- Given the unoriented marked pairs, the backward conditional mean is a
sum of independent contributions indexed by the low orientations. Its
conditional mean square has the fourth-gap variance bound of §12.4(b). -/
theorem backward_orientation_mean_square {ι : Type*} [Fintype ι]
    (Δ : ι → ℝ) (c m : ℝ) (hc : 0 ≤ c) (hΔ : ∀ i, 0 ≤ Δ i)
    (hclip : ∀ i, c*Δ i ≤ 1) :
    let p (i : ι) : Set.Icc (0 : ℝ) 1 :=
      ⟨(1+c*Δ i)/2, by
        have h := mul_nonneg hc (hΔ i)
        exact ⟨by linarith, by linarith [hclip i]⟩⟩
    let w (i : ι) := c*(Δ i)^2 / (1+c*Δ i)
    (∫ b : ι → Bool, ((∑ i, if b i = true then w i else 0)-m)^2
      ∂(Measure.pi (fun i => bernoulliMeasure true false (p i)))) ≤
    (c^2/2)*(∑ i, (Δ i)^4)+((c/2)*(∑ i, (Δ i)^2)-m)^2 := by
  intro p w
  rw [forward_bernoulli_mean_square]
  have hmean (i : ι) : (p i : ℝ)*w i = (c/2)*(Δ i)^2 := by
    exact backward_pair_mean c (Δ i) hc (hΔ i)
  have hsquare (i : ι) : (p i : ℝ)*(w i)^2 ≤ (c^2/2)*(Δ i)^4 := by
    change (1+c*Δ i)/2 * (c*(Δ i)^2 / (1+c*Δ i))^2 ≤ (c^2/2)*(Δ i)^4
    rw [show (c^2/2)*(Δ i)^4 = (c^2*(Δ i)^4)/2 by ring]
    exact backward_pair_second_moment c (Δ i) hc (hΔ i)
  simp only [hmean, ← Finset.mul_sum]
  apply add_le_add_left
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (p i : ℝ)*(w i)^2 := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (p i).2.1 (sub_le_self _ (p i).2.1)) (sq_nonneg _)
    _ ≤ _ := hsquare i

end
end WindowMerge

module

public import Joined.MatchingLabelEnergy
public import Joined.MatchingLabelKernel
public import Joined.RoundingLinearMaximal

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Average the coefficient bound under the actual aggregated
label permutation law. -/
theorem matching_label_weight_coefficient_energy {n : ℕ} (c : Fin n → ℝ) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (π : Equiv.Perm (Fin n)) :
    (∑ σ, matchingLabelWeight p π σ*(∑ x, (c (σ x)-c x)^2)) ≤ 4*p*(∑ x, (c x)^2) := by
  have H := matching_label_weight_expectation p π (fun σ => ∑ x, (c (σ x)-c x)^2)
  simp only [Algebra.algebraMap_self,RingHom.id_apply] at H
  rw [H]
  exact matching_label_coefficient_energy c p hp π

/-- The central score change has the sampling-fraction energy
bound when the original order is uniform. -/
theorem matching_order_linear_energy {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (c : Fin n → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (π : Equiv.Perm (Fin n)) :
    (∑ σ, matchingLabelWeight p π σ*
      (𝔼 o : Equiv.Perm (Fin n), (score (fun x => c (σ x)-c x) (orderedPrefix o k))^2)) ≤
      ((k : ℝ)/n)*(4*p*(∑ x, (c x)^2)) := by
  have hPrefix (σ : Equiv.Perm (Fin n)) :
      (𝔼 o : Equiv.Perm (Fin n), (score (fun x => c (σ x)-c x) (orderedPrefix o k))^2) =
      𝔼 X ∈ slice n k, (score (fun x => c (σ x)-c x) X)^2 :=
    uniform_order_prefix hn (fun X => (score (fun x => c (σ x)-c x) X)^2)
  simp only [hPrefix]
  simp only [score]
  have H := matching_label_weight_expectation p π (fun σ =>
    𝔼 X ∈ slice n k, (∑ x ∈ X, (c (σ x)-c x))^2)
  simp only [Algebra.algebraMap_self,RingHom.id_apply] at H
  rw [H]
  exact matching_label_linear_energy hk hn c p hp π

/-- The uniform error in replacing the normalized score change
by its central value has an additional width-to-population factor. -/
theorem matching_order_linear_maximal_energy {n k W : ℕ}
    (hk : 2 ≤ k-W) (hn : 2*(k+W) ≤ n)
    (c : Fin n → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (π : Equiv.Perm (Fin n)) :
    let d (σ : Equiv.Perm (Fin n)) (x : Fin n) := c (σ x)-c x
    let B (σ : Equiv.Perm (Fin n)) (t : ℕ) (o : Equiv.Perm (Fin n)) :=
      (((n-k : ℕ) : ℝ)/((n-t : ℕ) : ℝ))*score (d σ) (orderedPrefix o t)
    (∑ σ, matchingLabelWeight p π σ*(𝔼 o : Equiv.Perm (Fin n),
      ((range (2*W+1)).sup' nonempty_range_add_one fun j => |B σ (k-W+j) o-B σ k o|)^2)) ≤
      (512*(W : ℝ)/(n : ℝ))*(4*p*(∑ x, (c x)^2)) := by
  classical
  intro d B
  let C := (512*(W : ℝ)/(n : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have hd (σ : Equiv.Perm (Fin n)) : ∑ x, d σ x = 0 := by
    simp only [d,sum_sub_distrib,Equiv.sum_comp,sub_self]
  have hσ (σ : Equiv.Perm (Fin n)) :
      (𝔼 o : Equiv.Perm (Fin n),
        ((range (2*W+1)).sup' nonempty_range_add_one fun j => |B σ (k-W+j) o-B σ k o|)^2) ≤
          C*(∑ x, (d σ x)^2) :=
    rounding_linear_prefix_maximal hk (show k+W = k+W from rfl) (by omega) (d σ) (hd σ)
  refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hσ σ)
    ((matching_label_weight_probability p hp π).1 σ)).trans ?_
  have H (σ : Equiv.Perm (Fin n)) :
      matchingLabelWeight p π σ*(C*(∑ x, (d σ x)^2)) =
        C*(matchingLabelWeight p π σ*(∑ x, (d σ x)^2)) := by ring
  simp only [H,← mul_sum]
  exact mul_le_mul_of_nonneg_left (matching_label_weight_coefficient_energy c p hp π) hC

end WindowRanks

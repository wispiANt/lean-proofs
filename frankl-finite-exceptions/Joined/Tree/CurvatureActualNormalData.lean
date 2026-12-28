module

public import Joined.Tree.CurvatureActualCoefficient
public import Joined.Tree.CurvatureActualScoreBudget
public import Joined.Tree.CurvatureCutoffTailActual
public import Joined.Tree.CurvatureTwoPartCoordinates

@[expose] public section

open Finset Window WindowRanks LastTools
open scoped BigOperators

namespace WindowTree

/-- The two parts of the normalized central score, with the proof
that their raw cubic sums partition the original coefficient sum. -/
theorem curvature_actual_normal_data {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hKi : 2*b.K ≤ b.m) (hgi : 2*b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c) (P : ℝ) (hP : 0 < P) :
    let cI (x : Fin b.m) := c (rankPairInside b hm x)/P
    let cO (x : Fin b.N) := c (rankPairOutside b hm x)/P
    let z (U : Row b.m) (V : Row b.N) := score cI U+score cO V
    let E₁ := smean (univ : Row b.m) b.K (fun X => (score cI X)^2)
    let E₂ := smean (univ : Row b.N) b.g (fun X => (score cO X)^2)
    Centered cI ∧ Centered cO ∧
    (∀ x, |cI x| ≤ 2*(M/P)) ∧ (∀ x, |cO x| ≤ 2*(M/P)) ∧
    (∑ x, |cI x|^3)+(∑ x, |cO x|^3) = (∑ x, |c x|^3)/P^3 ∧
    E₁+E₂ ≤ (M/P)^2 ∧
    (∀ o : ChainOrders b, z (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g) =
      score c ((chainOfOrders o).row 0)/P) := by
  intro cI cO z E₁ E₂
  have hB := curvature_actual_coefficient_bound f hf hm (by omega) (by omega) (by omega) (by omega) m c hc
  obtain ⟨hCI,hCO,_,_,_⟩ := curvature_actual_score_budget f hf hm hK hg hKi hgi m c hc
  have hC₁ : Centered cI := by simp only [Centered,cI,← sum_div,hCI,zero_div]
  have hC₂ : Centered cO := by simp only [Centered,cO,← sum_div,hCO,zero_div]
  refine ⟨hC₁,hC₂,fun x => ?_,fun x => ?_,?_,?_,?_⟩
  · dsimp only [cI]
    rw [abs_div,abs_of_pos hP,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hB _) hP.le
  · dsimp only [cO]
    rw [abs_div,abs_of_pos hP,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hB _) hP.le
  · have hMapI : (univ : Row b.m).map (rankPairInside b hm) = initialSegment a.n b.m :=
      map_orderEmbOfFin_univ _ _
    have hMapO : (univ : Row b.N).map (rankPairOutside b hm) = (initialSegment a.n b.m)ᶜ :=
      map_orderEmbOfFin_univ _ _
    simp only [cI,cO,abs_div,abs_of_pos hP,div_pow,← sum_div,← add_div]
    congr 1
    have hI := sum_map (univ : Row b.m) (rankPairInside b hm) (fun x => |c x|^3)
    have hO := sum_map (univ : Row b.N) (rankPairOutside b hm) (fun x => |c x|^3)
    rw [hMapI] at hI
    rw [hMapO] at hO
    rw [← hI,← hO,sum_add_sum_compl]
  · have hz (o : ChainOrders b) : z (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g) =
        score c ((chainOfOrders o).row 0)/P := by
      dsimp only [z]
      rw [chain_row_as_rank_pair hm,curvature_score_rank_pair]
      simp [cI,cO,score,← sum_div,add_div]
    have hh := (curvature_private_original_square f hf hm hK hg (by omega) (by omega) m c hc).1
    have h' := div_le_div_of_nonneg_right hh (sq_nonneg P)
    have he : f.average (fun o _ => (score c ((chainOfOrders o).row 0))^2)/P^2 =
        f.average (fun o _ => (score c ((chainOfOrders o).row 0)/P)^2) := by
      simp only [div_pow,PrivateRankTests.average,Window.expectation,div_eq_mul_inv,mul_assoc,sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [he,← div_pow] at h'
    simp only [← hz] at h'
    rw [curvature_private_central_coordinates f hf hm (by omega) (by omega) (fun X Y => (z X Y)^2)] at h'
    have hM₁ : (𝔼 X ∈ slice b.m b.K, score cI X) = 0 := by
      change smean (univ : Row b.m) b.K (fun X => ∑ j ∈ X,cI j) = 0
      rw [smean_linear (by simpa using (show b.K ≤ b.m by omega)),show (∑ j,cI j) = 0 from hC₁,mul_zero]
    have hM₂ : (𝔼 X ∈ slice b.N b.g, score cO X) = 0 := by
      change smean (univ : Row b.N) b.g (fun X => ∑ j ∈ X,cO j) = 0
      rw [smean_linear (by simpa using (show b.g ≤ b.N by omega)),show (∑ j,cO j) = 0 from hC₂,mul_zero]
    have hS₁ : (slice b.m b.K).Nonempty := powersetCard_nonempty.mpr (by simpa using (show b.K ≤ b.m by omega))
    have hS₂ : (slice b.N b.g).Nonempty := powersetCard_nonempty.mpr (by simpa using (show b.g ≤ b.N by omega))
    simp only [z,add_sq,expect_add_distrib,← mul_expect,expect_const hS₁,expect_const hS₂,
      hM₂,mul_zero,expect_const_zero,add_zero] at h'
    exact h'
  · intro o
    dsimp only [z]
    rw [chain_row_as_rank_pair hm,curvature_score_rank_pair]
    simp [cI,cO,score,← sum_div,add_div]

end WindowTree

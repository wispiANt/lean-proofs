module

public import Joined.Tree.CurvatureActualCoefficient
public import Joined.Tree.CurvatureActualFourthTail
public import Joined.Tree.CurvatureActualScoreBudget
public import Joined.Tree.CurvatureAmbientPairReads

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- Central score and original cutoff second moments for the
actual finite cutoff probability, including its private coin. -/
theorem curvature_private_original_square {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : b.K ≤ b.m) (hO : b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c) :
    let Z (o : ChainOrders b) := score c ((chainOfOrders o).row 0)
    f.average (fun o _ => (Z o)^2) ≤ (M : ℝ)^2 ∧ |m| ≤ M := by
  intro Z
  obtain ⟨hMean,_⟩ := private_central_score_moments f hf hm hK hg hI hO c hp.1
  have hMass (t : ℝ) : f.average (fun _ _ => t) = t := by
    unfold PrivateRankTests.average Window.expectation
    rw [← expect_eq_sum_div_card]
    simp only [← sum_mul,hf.2.1,one_mul,Fintype.expect_const]
  have hT : f.average (fun o u => (f.cutoff o u : ℝ)^2) ≤ (M : ℝ)^2 := by
    rw [← hMass ((M : ℝ)^2)]
    unfold PrivateRankTests.average Window.expectation
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro o _
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hf.1 u)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (private_cutoff_abs_bound f hf o u) 2
  refine ⟨(private_projected_score_square_le f hf m c hp hMean).trans hT,?_⟩
  have hZero := hp.2.1
  unfold PrivateRankTests.average Window.expectation at hZero hMean hMass
  simp only [mul_sub,sum_sub_distrib,sub_div] at hZero
  rw [hMass,hMean,sub_zero] at hZero
  have hEq : (𝔼 o : ChainOrders b, ∑ u, f.weight u*(f.cutoff o u : ℝ)) = m := by
    rw [expect_eq_sum_div_card]
    exact sub_eq_zero.mp hZero
  rw [← hEq]
  exact private_cutoff_conditional_abs_bound f hf univ

/-- The fourth-tail estimate for the actual central projected
score under the cutoff's full private probability. -/
theorem curvature_private_actual_fourth_tail {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hI : 2*b.K ≤ b.m) (hO : 2*b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected m c)
    (u : ℝ) (hu : 0 < u) (huM : 80*M ≤ u) :
    let Z (o : ChainOrders b) := score c ((chainOfOrders o).row 0)
    f.average (fun o _ => if 2*u < |Z o| then (Z o)^4 else 0) ≤
      1728*(M : ℝ)^2*f.average (fun o t => ((f.cutoff o t : ℝ)-m-Z o)^2) := by
  intro Z
  let A := curvatureAmbientInterval b.m 0 b.K
  let B := curvatureAmbientInterval b.N 0 b.g
  let C (x : Fin b.m) := c (rankPairInside b hm x)
  let D (x : Fin b.N) := c (rankPairOutside b hm x)
  let z₁ (o : ChainOrders b) := score C (o.1 • A)
  let z₂ (o : ChainOrders b) := score D (o.2 • B)
  have hScore (o : ChainOrders b) : Z o = z₁ o+z₂ o := by
    dsimp only [Z]
    rw [← curvature_ambient_row_is_chain hm o 0]
    simp only [z₁,z₂,A,B,C,D,curvatureAmbientRow,Int.add_zero,Int.sub_zero,Int.toNat_natCast,
      curvature_score_rank_pair]
    rfl
  have hC : Centered C := (curvature_actual_score_budget f hf hm hK hg hI hO m c hp).1
  have hD : Centered D := (curvature_actual_score_budget f hf hm hK hg hI hO m c hp).2.1
  have hCoeff := curvature_actual_coefficient_bound f hf hm (by omega) (by omega) (by omega) (by omega) m c hp
  have hA : A ∈ slice b.m b.K := curvature_ambient_interval_size (by omega)
  have hB : B ∈ slice b.N b.g := curvature_ambient_interval_size (by omega)
  obtain ⟨hSquare,hm'⟩ := curvature_private_original_square f hf hm hK hg (by omega) (by omega) m c hp
  have hParts : (𝔼 o : ChainOrders b, (z₁ o)^2)+(𝔼 o : ChainOrders b, (z₂ o)^2) ≤ (M : ℝ)^2 := by
    have hInd : (𝔼 o : ChainOrders b, z₁ o*z₂ o) = 0 := by
      change (𝔼 o : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N), z₁ o*z₂ o) = 0
      rw [← univ_product_univ,expect_product]
      simp only [z₁,z₂,← mul_expect]
      have hZ₂ : (𝔼 p : Equiv.Perm (Fin b.N), score D (p • B)) = 0 := by
        rw [uniform_permuted_row hB (score D)]
        change LastTools.smean (univ : Row b.N) b.g (fun X => ∑ x ∈ X,D x) = 0
        rw [LastTools.smean_linear (by simpa using (show b.g ≤ b.N by omega))]
        have h : ∑ x,D x = 0 := hD
        rw [h,mul_zero]
      simp only [hZ₂,mul_zero,Fintype.expect_const]
    have h := hSquare
    unfold PrivateRankTests.average Window.expectation at h
    rw [← expect_eq_sum_div_card] at h
    simp only [← sum_mul,hf.2.1,one_mul] at h
    change (𝔼 o : ChainOrders b, (Z o)^2) ≤ (M : ℝ)^2 at h
    have he (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hScore,he,expect_add_distrib,← mul_expect,hInd,mul_zero,add_zero] at h
    exact h
  have hCoin (t : Fin f.count) :
      (𝔼 o : ChainOrders b, (if 2*u < |Z o| then (Z o)^4 else 0)) ≤
        (1728*(M : ℝ)^2)*(𝔼 o : ChainOrders b, ((f.cutoff o t : ℝ)-m-Z o)^2) := by
    have hT (o : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N)) :
        |(f.cutoff o t : ℝ)-m| ≤ 2*(2*(M : ℝ)) :=
      (abs_sub ..).trans (by linarith only [private_cutoff_abs_bound f hf o t,hm',(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
    have hh := curvature_actual_score_fourth_tail hA hB (by omega) (by omega) (by omega) (by omega)
      C D hC hD (2*M) m u (by positivity) (fun _ => hCoeff _) (fun _ => hCoeff _)
      (fun o => (f.cutoff o t : ℝ)) hT hu (by linarith only [huM])
    dsimp only at hh
    change (𝔼 o : ChainOrders b, if 2*u < |z₁ o+z₂ o| then (z₁ o+z₂ o)^4 else 0) ≤
      1728*(𝔼 o : ChainOrders b, ((f.cutoff o t : ℝ)-m-(z₁ o+z₂ o))^2)*
        ((𝔼 o : ChainOrders b, (z₁ o)^2)+(𝔼 o : ChainOrders b, (z₂ o)^2)) at hh
    simp only [← hScore] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left hParts (by positivity)).trans_eq ?_)
    ring
  unfold PrivateRankTests.average Window.expectation
  simp only [← expect_eq_sum_div_card,expect_sum_comm,← mul_expect]
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_left_comm (1728*(M : ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (hCoin t) (hf.1 t)

end WindowTree

module

public import Joined.PrivateProjectionEnergy
public import Joined.Tree.CurvatureScoreRates

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Per-population square budgets of the actual projected score.
The two parts retain their separate widths. -/
theorem curvature_actual_score_budget {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : 2 ≤ b.K) (hg : 2 ≤ b.g) (hKi : 2*b.K ≤ b.m) (hgi : 2*b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected μ c) :
    let S := (∑ x, (c (rankPairInside b hm x))^2)/(b.m : ℝ)
    let T := (∑ y, (c (rankPairOutside b hm y))^2)/(b.N : ℝ)
    (∑ x, c (rankPairInside b hm x)) = 0 ∧
    (∑ y, c (rankPairOutside b hm y)) = 0 ∧
    0 ≤ S ∧ 0 ≤ T ∧ S+T ≤ 2*(M : ℝ)^2 / (min b.K b.g : ℕ) := by
  intro S T
  let I := initialSegment a.n b.m
  have hMapI : (univ : Row b.m).map (rankPairInside b hm) = I := map_orderEmbOfFin_univ _ _
  have hMapO : (univ : Row b.N).map (rankPairOutside b hm) = Iᶜ := map_orderEmbOfFin_univ _ _
  have hC := hp.1.1
  have hD := hp.1.2
  change (∑ x ∈ I,c x) = 0 at hC
  change (∑ x ∈ Iᶜ,c x) = 0 at hD
  rw [← hMapI,sum_map] at hC
  rw [← hMapO,sum_map] at hD
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨hC,hD,hS,hT,?_⟩
  obtain ⟨hMean,hSq⟩ := private_central_score_moments f hf hm hK hg (by omega) (by omega) c hp.1
  have hTbound : f.average (fun o u => (f.cutoff o u : ℝ)^2) ≤ (M : ℝ)^2 := by
    unfold PrivateRankTests.average Window.expectation
    rw [← expect_eq_sum_div_card]
    refine (expect_le_expect (g := fun _ => (M : ℝ)^2) fun o _ => ?_).trans_eq (Fintype.expect_const _)
    calc
      _ ≤ ∑ u, f.weight u*(M : ℝ)^2 := by
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hf.1 u)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (private_cutoff_abs_bound f hf o u) 2
      _ = _ := by rw [← sum_mul,hf.2.1,one_mul]
  have H := (private_projected_score_square_le f hf μ c hp hMean).trans hTbound
  simp only [I] at hMapI hMapO
  rw [hSq,← hMapO,← hMapI,sum_map,sum_map] at H
  have hFactor (k n : ℕ) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
      (1/2 : ℝ) ≤ 1-((k : ℝ)-1)/((n : ℝ)-1) := by
    have hp₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp₂ : (2 : ℝ)*k ≤ n := by exact_mod_cast hn
    have h := (div_le_iff₀ (show (0 : ℝ) < n-1 by linarith)).mpr
      (show (k : ℝ)-1 ≤ (1/2)*((n : ℝ)-1) by linarith)
    linarith only [h]
  have hS₁ (x : ℝ) (hx : 0 ≤ x) (k n : ℕ) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
      (k : ℝ)/2*(x/n) ≤ ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1))*x := by
    calc
      _ = (1/2 : ℝ)*((k : ℝ)/n*x) := by ring
      _ ≤ (1-((k : ℝ)-1)/((n : ℝ)-1))*((k : ℝ)/n*x) :=
        mul_le_mul_of_nonneg_right (hFactor k n hk hn) (by positivity)
      _ = _ := by ring
  have hKS : (b.K : ℝ)/2*S + (b.g : ℝ)/2*T ≤ (M : ℝ)^2 :=
    (add_le_add (hS₁ _ (sum_nonneg fun _ _ => sq_nonneg _) _ _ hK hKi)
      (hS₁ _ (sum_nonneg fun _ _ => sq_nonneg _) _ _ hg hgi)).trans H
  let k := ((min b.K b.g : ℕ) : ℝ)
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast (show 0 < min b.K b.g by omega)
  have hkI : k ≤ b.K := by dsimp only [k]; exact_mod_cast min_le_left b.K b.g
  have hkO : k ≤ b.g := by dsimp only [k]; exact_mod_cast min_le_right b.K b.g
  have hs := add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkI (by norm_num : (0 : ℝ) ≤ 2)) hS)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkO (by norm_num : (0 : ℝ) ≤ 2)) hT)
  change S+T ≤ 2*(M : ℝ)^2/k
  apply (le_div_iff₀ hk).mpr
  nlinarith only [hs,hKS]

end WindowTree

namespace WindowTree

/-- Normalized score drift and energy on each adjacent short-window
step, in either reading direction. -/
theorem curvature_projected_score_steps {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 2*b.K ≤ b.m) (hgi : 2*b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (hp : f.Projected μ c) (P : ℝ) (hP : 0 < P) :
    let K := ((min b.K b.g : ℕ) : ℝ)
    let Δ (i j : ℤ) (o : ChainOrders b) := score c ((chainOfOrders o).row j)/P-
      score c ((chainOfOrders o).row i)/P
    ∀ i : ℤ, |i| ≤ (M : ℤ) →
      ((𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (Δ i (i-1)) (backwardChainHistory i) o|) ≤
        4*M/(K*P) ∧ (𝔼 o : ChainOrders b, (Δ i (i-1) o)^2) ≤ 4*M^2/(K*P^2)) ∧
      ((𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1) (Δ i (i+1)) (forwardChainHistory i) o|) ≤
        4*M/(K*P) ∧ (𝔼 o : ChainOrders b, (Δ i (i+1) o)^2) ≤ 4*M^2/(K*P^2)) := by
  intro K Δ i hi
  obtain ⟨hc,hd,hS,hT,hE⟩ := curvature_actual_score_budget f hf hm (by omega) (by omega) hKi hgi μ c hp
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < min b.K b.g by omega)
  have hki : (min b.K b.g : ℤ) ≤ b.K := by exact_mod_cast min_le_left b.K b.g
  have hgi' : (min b.K b.g : ℤ) ≤ b.g := by exact_mod_cast min_le_right b.K b.g
  have hi' := abs_le.mp hi
  have hI₀ : 0 < (b.K : ℤ)+i := by omega
  have hO₀ : 0 < (b.g : ℤ)-i := by omega
  have hI : (b.K : ℤ)+i < b.m := by omega
  have hO : (b.g : ℤ)-i < b.N := by omega
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  have hke : (k : ℤ) = (b.K : ℤ)+i := Int.toNat_of_nonneg hI₀.le
  have hle : (l : ℤ) = (b.g : ℤ)-i := Int.toNat_of_nonneg hO₀.le
  have hk₁ : K/2 ≤ k := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp only [K]
    exact_mod_cast (show min b.K b.g ≤ k*2 by omega)
  have hl₁ : K/2 ≤ l := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp only [K]
    exact_mod_cast (show min b.K b.g ≤ l*2 by omega)
  have hk₂ : K/2 ≤ (b.m-k : ℕ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp only [K]
    exact_mod_cast (show min b.K b.g ≤ (b.m-k)*2 by omega)
  have hl₂ : K/2 ≤ (b.N-l : ℕ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    dsimp only [K]
    exact_mod_cast (show min b.K b.g ≤ (b.N-l)*2 by omega)
  have hb := curvature_actual_chain_score_backward hm i hI₀ hI hO₀ hO c P hP hc hd
  have hf' := curvature_actual_chain_score_forward hm i hI₀ hI hO₀ hO c P hP hc hd
  have r (x y : ℝ) (hx : K/2 ≤ x) (hy : K/2 ≤ y) :=
    curvature_step_scale M K P 2 _ _ x y (Nat.cast_nonneg _) hK hP hS hT (by norm_num) hE hx hy
  have hbr := r k (b.N-l : ℕ) hk₁ hl₂
  have hfr := r (b.m-k : ℕ) l hk₂ hl₁
  have he : (2 : ℝ)*Real.sqrt (2*2) = 4 := by norm_num
  norm_num only [he,show (2 : ℝ)*2 = 4 by norm_num] at hbr hfr
  exact ⟨⟨hb.1.trans hbr.1,hb.2.trans hbr.2⟩,⟨hf'.1.trans hfr.1,hf'.2.trans hfr.2⟩⟩

end WindowTree

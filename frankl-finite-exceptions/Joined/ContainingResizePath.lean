module

public import Joined.ContainingResizeNorm
public import Joined.UniformResizePathLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The discrepancy of the actual containing shrink path is linear
in the number of steps. The estimate compares to a fresh uniform
containing aggregate at the final rank. -/
theorem containing_shrink_path_bound {n a k N : ℕ}
    (ha : 0 < a) (hak : a ≤ k) (hSparse : (k+N)+(k+N) ≤ n) (hRoom : k+N ≤ n)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1) (hRatio : (a : ℝ)/k ≤ ρ) (F : Row n → ℝ) :
    let C := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j
    lNorm (slice n a) 2 (fun X =>
      (𝔼 A ∈ (slice n (k+N)).filter (X ⊆ ·), 𝔼 B ∈ A.powersetCard k, F B)-
        containingRankMean k F X) ≤
      (N : ℝ)*(3*C/((k : ℝ)+1))*lNorm (slice n k) 2 F := by
  intro C
  let ν := lNorm (slice n a) 2
  let D := 3*C/((k : ℝ)+1)
  let R (i : ℕ) := k+N-i
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL (S : Finset (Row n)) (f : Row n → ℝ) :
      lNorm S 2 f = Real.sqrt (𝔼 z ∈ S, (f z)^2) := by
    simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,expect_eq_sum_div_card,expectation]
  have hZero : ν 0 = 0 := by simp [ν,hL]
  have hAdd (f g : Row n → ℝ) : ν (f+g) ≤ ν f+ν g := by
    simp only [ν,hL,Pi.add_apply]
    have hb : (univ : Finset Bool) = {true,false} := by decide
    simpa [hb] using sqrt_expect_square_sum (slice n a) (univ : Finset Bool)
      (fun x => if x then f else g)
  have hRank (i : ℕ) (hi : i < N) : R i = R (i+1)+1 := by dsimp [R]; omega
  have hK (i : ℕ) (hi : i < N) : k ≤ R (i+1) := by dsimp [R]; omega
  have hStep (i : ℕ) (hi : i < N) (f : Row n → ℝ) :
      lNorm (slice n (R i)) 2 (dropOneMean f) ≤ lNorm (slice n (R (i+1))) 2 f := by
    rw [hRank i hi]
    exact drop_mean_lnorm_two (show R (i+1) < n by dsimp [R]; omega) f
  have hDefect (i : ℕ) (hi : i < N) (f : Row n → ℝ) :
      ν (containingRankMean (R i) (dropOneMean f)-containingRankMean (R (i+1)) f) ≤
        D*lNorm (slice n (R (i+1))) 2 f := by
    rw [hRank i hi]
    have hRat : (a : ℝ)/R (i+1) ≤ ρ :=
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < k by omega))
        (by exact_mod_cast hK i hi)).trans hRatio
    have H := containing_shrink_defect_norm ha (hak.trans (hK i hi))
      (show R (i+1) < n by dsimp [R]; omega)
      (show R (i+1)+R (i+1) ≤ n by dsimp [R]; omega) ρ hρ hRat f
    have hd : (3*C/((R (i+1) : ℝ)+1)) ≤ D := by
      dsimp only [D]
      have hKR : (k : ℝ) ≤ R (i+1) := by exact_mod_cast hK i hi
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    refine H.trans (mul_le_mul_of_nonneg_right hd ?_)
    rw [hL]
    positivity
  have H := conditional_kernel_telescoping_seminorm (fun _ => dropOneMean)
    (fun i => containingRankMean (R i)) F N (fun i => lNorm (slice n (R i)) 2) ν
    hZero hAdd D hD hStep hDefect
  have hR₀ : R 0 = k+N := Nat.sub_zero _
  have hRN : R N = k := Nat.add_sub_cancel_right _ _
  rw [hR₀,hRN] at H
  refine le_trans (le_of_eq ?_) H
  apply congrArg ν
  funext X
  change (𝔼 A ∈ (slice n (k+N)).filter (X ⊆ ·), 𝔼 B ∈ A.powersetCard k, F B)-
      containingRankMean k F X =
    containingRankMean (k+N) (backwardTest (fun _ => dropOneMean) F N 0) X-
      containingRankMean k F X
  congr 1
  have hs : hiddenPartRows .contains (k+N) X = (slice n (k+N)).filter (X ⊆ ·) := by
    ext A
    simp only [hiddenPartRows,mem_filter]
  rw [containingRankMean,hs]
  change _ = 𝔼 A ∈ (slice n (k+N)).filter (X ⊆ ·), backwardTest (fun _ => dropOneMean) F N 0 A
  apply expect_congr rfl
  intro A hA
  have hCard := (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have hAll : A.powersetCard (k+N) = {A} := by
    rw [← hCard,powersetCard_self]
  have H' := population_shrink_path_law A (show N ≤ k+N by omega) hCard.symm.le F
  rw [hAll,expect_singleton,Nat.add_sub_cancel_right] at H'
  exact H'.symm

end WindowRanks

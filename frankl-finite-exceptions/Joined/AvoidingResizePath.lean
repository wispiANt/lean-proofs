module

public import Joined.ConditionalKernelTelescoping
public import Joined.HiddenLevelDecomposition
public import Joined.ResizeRankContraction

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem slice_lnorm_two {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    lNorm S 2 f = Real.sqrt (𝔼 x ∈ S, (f x)^2) := by
  simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,expect_eq_sum_div_card,expectation]

private theorem square_of_expect_le {Ω : Type*} (S : Finset Ω) (F : Ω → ℝ) :
    (𝔼 x ∈ S, F x)^2 ≤ 𝔼 x ∈ S, (F x)^2 := by
  by_cases h : S.Nonempty
  · have H := expect_mul_sq_le_sq_mul_sq S F (fun _ => 1)
    simpa only [mul_one,one_pow,expect_const h] using H
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Uniform resize kernels contract the slice second moment. -/
theorem grow_mean_lnorm_two {n k : ℕ} (hk : k < n) (F : Row n → ℝ) :
    lNorm (slice n k) 2 (growOneMean F) ≤ lNorm (slice n (k+1)) 2 F := by
  rw [slice_lnorm_two,slice_lnorm_two]
  apply Real.sqrt_le_sqrt
  refine (expect_le_expect (fun X _ => square_of_expect_le Xᶜ (fun x => F (insert x X)))).trans_eq ?_
  simpa only [slice,compl_eq_univ_sdiff] using
    expect_grow_population (univ : Row n) (by simpa using hk) (fun X => (F X)^2)

theorem drop_mean_lnorm_two {n k : ℕ} (hk : k < n) (F : Row n → ℝ) :
    lNorm (slice n (k+1)) 2 (dropOneMean F) ≤ lNorm (slice n k) 2 F := by
  rw [slice_lnorm_two,slice_lnorm_two]
  apply Real.sqrt_le_sqrt
  refine (expect_le_expect (fun X _ => square_of_expect_le X (fun x => F (X.erase x)))).trans_eq ?_
  exact expect_drop_population (univ : Row n) (by simpa using hk) (fun X => (F X)^2)

/-- Shrinking a uniform avoiding row preserves uniform avoidance at
the smaller size. -/
theorem avoiding_drop_exact {n k : ℕ} (X : Row n) (hFit : k < Xᶜ.card) (F : Row n → ℝ) :
    avoidingRankMean (k+1) (dropOneMean F) X = avoidingRankMean k F X :=
  expect_drop_population Xᶜ hFit F

/-- The operator defect from a sequence of growing steps is linear
in the number of steps, with the actual Markov transitions at each rank. -/
theorem avoiding_grow_path_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (n a k N : ℕ), 0 < a → a ≤ 6*(k+1) → k+N ≤ 6*a →
        5*(a+(k+N)) ≤ 4*n → K₀ ≤ a+(k+1) → ∀ F : Row n → ℝ,
      lNorm (slice n a) 2 (fun X =>
        avoidingRankMean k (backwardTest (fun _ => growOneMean) F N 0) X-
          avoidingRankMean (k+N) F X) ≤
        (N : ℝ)*(C/((a : ℝ)+(k+1 : ℕ)))*lNorm (slice n (k+N)) 2 F := by
  obtain ⟨K₀,C,hC,H⟩ := avoiding_grow_defect_operator
  refine ⟨K₀,C,hC,?_⟩
  intro n a k N ha hab hba hn hK₀ F
  let ν := lNorm (slice n a) 2
  let D := C/((a : ℝ)+(k+1 : ℕ))
  have hLen (i : ℕ) (hi : i < N) : k+i < n := by omega
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hZero : ν 0 = 0 := by simp [ν,slice_lnorm_two]
  have hAdd (f g : Row n → ℝ) : ν (f+g) ≤ ν f+ν g := by
    simp only [ν,slice_lnorm_two,Pi.add_apply]
    let S := slice n a
    have Hsum := sqrt_expect_square_sum S (univ : Finset Bool) (fun b => if b then f else g)
    have hb : (univ : Finset Bool) = {true,false} := by decide
    simpa [S,hb] using Hsum
  have hStep (i : ℕ) (hi : i < N) (f : Row n → ℝ) :
      lNorm (slice n (k+i)) 2 (growOneMean f) ≤ lNorm (slice n (k+(i+1))) 2 f := by
    simpa only [← Nat.add_assoc] using grow_mean_lnorm_two (hLen i hi) f
  have hDefect (i : ℕ) (hi : i < N) (f : Row n → ℝ) :
      ν (avoidingRankMean (k+i) (growOneMean f)-avoidingRankMean (k+(i+1)) f) ≤
        D*lNorm (slice n (k+(i+1))) 2 f := by
    have h := H n a (k+i) ha (by omega) (by omega) (by omega) (by omega) f
    have hN : 0 ≤ lNorm (slice n (k+i+1)) 2 f := by rw [slice_lnorm_two]; positivity
    have hC' : C/((a : ℝ)+(k+i+1 : ℕ)) ≤ D := by
      dsimp [D]
      exact div_le_div_of_nonneg_left hC.le (by positivity) (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) i])
    exact h.trans (by simpa only [← Nat.add_assoc] using mul_le_mul_of_nonneg_right hC' hN)
  have h := conditional_kernel_telescoping_seminorm (fun _ => growOneMean)
    (fun i => avoidingRankMean (k+i)) F N (fun i => lNorm (slice n (k+i)) 2) ν
    hZero hAdd D hD hStep hDefect
  change ν (avoidingRankMean k (backwardTest (fun _ => growOneMean) F N 0)-
    avoidingRankMean (k+N) F) ≤ _
  simpa only [Nat.add_zero,D] using h

end WindowRanks

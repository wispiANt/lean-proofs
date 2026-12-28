module

public import Joined.WindowHomogeneous.CountIntegral
public import Joined.WindowHomogeneous.LeafProjection
public import Joined.WindowHomogeneous.PathForward
public import Joined.WindowHomogeneous.RowMeanProof

@[expose] public section

/-! Norms of `a+G(A)` on the slice, and of `Y = a+G-(L/l)κ_GV`. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ : ℝ}

theorem linear_square (h : RowScores d m N v τ) {g : Fin N → ℝ} (hg : ∑ x, g x = 0) :
    setMean d m (fun U => (∑ i ∈ U, g i)^2) ≤ d*(∑ x, (g x)^2)/((N:ℝ)-1) ∧
      d*(∑ x, (g x)^2)/((N:ℝ)-1) ≤ 2*setMean d m (fun U => (∑ i ∈ U, g i)^2) := by
  have := h.nonempty
  have hc := h.card; have hl := h.large
  have hdN : d ≤ (univ : Finset (Fin N)).card := by rw [card_univ,Fintype.card_fin]; omega
  have h₁ := LastTools.smean_sq hdN (c := g) hg
  rw [setMean_eq_expectation,avg_eq_smean,h₁,card_univ,Fintype.card_fin]
  have hN : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hd : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₂ : 2*(d:ℝ) ≤ N := by exact_mod_cast (by omega : 2*d ≤ N)
  set S := ∑ x, (g x)^2 with hS
  have hS₀ : 0 ≤ S := sum_nonneg fun x _ => sq_nonneg _
  have e : (d:ℝ)*(N-d)/(N*(N-1))*S = d*S/(N-1)*((N-d)/N) := by
    have : (N:ℝ)-1 ≠ 0 := by linarith
    field_simp
  rw [e]
  have h₃ : 0 ≤ d*S/((N:ℝ)-1) := div_nonneg (by positivity) (by linarith)
  have h₄ : ((N:ℝ)-d)/N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h₅ : 1/2 ≤ ((N:ℝ)-d)/N := by rw [le_div_iff₀ (by linarith)]; linarith
  constructor <;> nlinarith

theorem affine_square (h : RowScores d m N v τ) (a : ℝ) {g : Fin N → ℝ} (hg : ∑ x, g x = 0) :
    setMean d m (fun U => (a+∑ i ∈ U, g i)^2) =
      a^2+setMean d m (fun U => (∑ i ∈ U, g i)^2) := by
  have := h.nonempty
  have e : (fun U : Finset (Fin N) => (a+∑ i ∈ U, g i)^2) = fun U =>
      (a^2+2*a*∑ i ∈ U, g i)+(∑ i ∈ U, g i)^2 := by funext U; ring
  rw [e,setMean_add,setMean_add,setMean_const,setMean_mul,setMean_linear h g hg]; ring

theorem slope_square (h : RowScores d m N v τ) (g : Fin N → ℝ) :
    (slope d v g)^2 ≤ d*(∑ x, (g x)^2)/((N:ℝ)-1) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (by have := h.card; have := h.large; omega : 1 < N)
  have h₁ := sum_mul_sq_le_sq_mul_sq univ v g
  have h₂ : (0:ℝ) < (N:ℝ)-1 := by linarith
  unfold slope
  rw [div_pow,div_le_div_iff₀ (by positivity) h₂]
  have h₃ : (d*∑ x, v x*g x)^2 ≤ ((N:ℝ)-1)*(d*∑ x, (g x)^2) := by
    rw [← h.norm]
    calc _ = (d:ℝ)^2*(∑ x, v x*g x)^2 := by ring
      _ ≤ (d:ℝ)^2*((∑ x, (v x)^2)*∑ x, (g x)^2) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = _ := by ring
  nlinarith

/-- `‖a+G-tκ_GV‖² ≤ 18‖a+G‖²` for `|t| ≤ 2`. -/
theorem shifted_square (h : RowScores d m N v τ) (a t : ℝ) (ht : |t| ≤ 2) {g : Fin N → ℝ}
    (hg : ∑ x, g x = 0) :
    setMean d m (fun U => (a+∑ i ∈ U, (g i-t*slope d v g*v i))^2) ≤
      18*setMean d m (fun U => (a+∑ i ∈ U, g i)^2) := by
  have h₁ := (linear_square h hg).2
  have h₂ := slope_square h g
  have hV := (linear_square h h.sum).1
  have hN : (1:ℝ) < N := by exact_mod_cast (by have := h.card; have := h.large; omega : 1 < N)
  rw [h.norm,div_self (by linarith)] at hV
  have h₃ := affine_square h a hg
  set A := setMean d m (fun U => (a+∑ i ∈ U, g i)^2) with hA
  have h₄ : setMean d m (fun U => (a+∑ i ∈ U, (g i-t*slope d v g*v i))^2) ≤
      2*A+2*(t*slope d v g)^2*setMean d m (fun U => (∑ i ∈ U, v i)^2) := by
    rw [hA,← setMean_mul,← setMean_mul,← setMean_add]
    refine setMean_mono fun U => ?_
    rw [sum_sub_distrib,← mul_sum]
    nlinarith [sq_nonneg ((a+∑ i ∈ U, g i)+t*slope d v g*∑ i ∈ U, v i)]
  have h₅ : t^2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have h₆ : setMean d m (fun U => (∑ i ∈ U, g i)^2) ≤ A := by
    rw [h₃]; linarith [sq_nonneg a]
  have h₇ : (t*slope d v g)^2 ≤ 8*A := by
    rw [mul_pow]
    have := mul_le_mul h₅ (h₂.trans h₁) (sq_nonneg _) (by norm_num)
    linarith
  have h₈ : (t*slope d v g)^2*setMean d m (fun U => (∑ i ∈ U, v i)^2) ≤
      (t*slope d v g)^2*1 := mul_le_mul_of_nonneg_left hV (sq_nonneg _)
  linarith

end WindowHomogeneous

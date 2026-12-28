module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Joined.SparseLocalShape

@[expose] public section

/-! Summable logarithmic bridge error after clipping (§6.2, Step 4). -/

open Finset

namespace Diffuse

private theorem sqrt_reciprocal_step (y : ℕ) (hy : 0 < y) :
    1 / ((y : ℝ) * Real.sqrt ((y : ℝ) + 1)) ≤
      4 * (1 / Real.sqrt (y : ℝ) - 1 / Real.sqrt ((y : ℝ) + 1)) := by
  let a := Real.sqrt (y : ℝ)
  let b := Real.sqrt ((y : ℝ) + 1)
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have ha : 0 < a := Real.sqrt_pos.mpr hy'
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha₂ : a ^ 2 = y := Real.sq_sqrt hy'.le
  have hb₂ : b ^ 2 = (y : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hy₁ : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have ha₁ : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb₁ : b ≤ 2 * a := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have hab : (b - a) * (b + a) = 1 := by nlinarith
  have hc : (b - a) * (3 * a) ≥ 1 := by
    rw [← hab]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha₁)
  change 1 / ((y : ℝ) * b) ≤ 4 * (1 / a - 1 / b)
  rw [show 1 / a - 1 / b = (b-a)/(a*b) by field_simp [ha.ne',hb.ne']]
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hy' hb) (mul_pos ha hb)]
  rw [← ha₂]
  have h₁ : 1 ≤ 4 * ((b-a)*a) := by
    linarith [mul_nonneg (sub_nonneg.mpr ha₁) ha.le]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha.le hb.le)
  convert h₂ using 1
  ring

private theorem bridge_log_step (r : ℝ) (hr : 0 < r) (y : ℕ) (hy : 0 < y) :
    Real.log (2 + ((y : ℝ) + 1) / r) - Real.log (2 + (y : ℝ) / r) ≤
      1 / (y : ℝ) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hp : 0 < 2 + (y : ℝ) / r := by positivity
  have hp' : 0 < 2 + ((y : ℝ) + 1) / r := by positivity
  rw [← Real.log_div hp'.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp' hp)).trans ?_
  have he : (2 + ((y : ℝ) + 1) / r) / (2 + (y : ℝ) / r) - 1 =
      1 / (2 * r + (y : ℝ)) := by
    field_simp
    ring
  rw [he]
  exact one_div_le_one_div_of_le hy' (by linarith)

/-- Abel summation of decreasing coefficients against the logarithmic
bridge bound. The cutoff starts at a positive lattice index. -/
theorem clipped_log_weight_sum (b : ℕ → ℝ) (lo hi : ℕ) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (r A K : ℝ) (hr : 0 < r) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hb₀ : ∀ n, 0 ≤ b n) (hb : ∀ n > 0, b n ≤ K / Real.sqrt (n : ℝ)) :
    (∑ i ∈ Ico lo hi, (b i - b (i+1)) * (A + Real.log (2 + (i : ℝ)/r))) ≤
      K * (A + Real.log (2 + (lo : ℝ)/r) + 4) / Real.sqrt (lo : ℝ) := by
  let E (i : ℕ) := A + Real.log (2 + (i : ℝ)/r)
  let F (i : ℕ) := b i * E i
  have hE (i : ℕ) : 0 ≤ E i := by
    exact add_nonneg hA (Real.log_nonneg (by
      linarith [show 0 ≤ (i : ℝ)/r by positivity]))
  have hdiff (i : ℕ) (hi' : i ∈ Ico lo hi) :
      b (i+1) * (E (i+1) - E i) ≤
      4*K * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ)+1)) := by
    have hi₀ : 0 < i := hlo.trans_le (mem_Ico.mp hi').1
    have hstep : E (i+1) - E i ≤ 1 / (i : ℝ) := by
      simpa [E, Nat.cast_add] using bridge_log_step r hr i hi₀
    have ht := mul_le_mul_of_nonneg_left hstep (hb₀ (i+1))
    have hbb := mul_le_mul_of_nonneg_right (hb (i+1) (by omega)) (by positivity : 0 ≤ 1/(i : ℝ))
    have h := mul_le_mul_of_nonneg_left (sqrt_reciprocal_step i hi₀) hK
    refine ht.trans (hbb.trans ?_)
    push_cast
    convert h using 1 <;> ring
  have hsum (f : ℕ → ℝ) : (∑ i ∈ Ico lo hi, (f (i + 1) - f i)) = f hi - f lo := by
    simpa [Nat.succ_eq_add_one] using Finset.sum_Ico_sub f hhi
  have hterm (i : ℕ) :
      (b i - b (i+1)) * E i = -(F (i+1) - F i) + b (i+1) * (E (i+1) - E i) := by
    dsimp [F]
    ring
  change (∑ i ∈ Ico lo hi, (b i - b (i+1)) * E i) ≤ _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum]
  have hrev : (∑ i ∈ Ico lo hi, (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ)+1))) =
      1 / Real.sqrt (lo : ℝ) - 1 / Real.sqrt (hi : ℝ) := by
    have he := hsum (fun i => 1 / Real.sqrt (i : ℝ))
    simp only [Nat.cast_add, Nat.cast_one] at he
    rw [← neg_sub, ← he, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hbhost := mul_le_mul_of_nonneg_right (hb lo hlo) (hE lo)
  have hF : 0 ≤ F hi := mul_nonneg (hb₀ _) (hE _)
  change -(F hi - F lo) + _ ≤ K * (E lo + 4) / Real.sqrt (lo : ℝ)
  have hh := sum_le_sum hdiff
  rw [← mul_sum, hrev] at hh
  have hrem : 0 ≤ 4*K * (1 / Real.sqrt (hi : ℝ)) := by positivity
  change b lo * E lo ≤ _ at hbhost
  dsimp [F] at *
  linarith [show K * (E lo + 4) / Real.sqrt (lo : ℝ) =
    (K / Real.sqrt (lo : ℝ))* E lo + 4*K*(1/Real.sqrt (lo : ℝ)) by ring]

end Diffuse

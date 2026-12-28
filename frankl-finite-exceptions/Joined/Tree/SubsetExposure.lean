module

public import Joined.SliceExtension
public import Joined.Tree.Likelihood
public import Joined.Tree.Reveal

@[expose] public section

open Finset LastTools WindowCompare
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Expose one element at a time from an actual uniform subset. The
denominator in the variance budget is the least number of labels still
available before a draw. -/
theorem subset_log_mgf (A : Finset α) (k : ℕ) (hk : k ≤ A.card)
    (f : Finset α → ℝ) (w : α → ℝ) (L osc : ℝ) (hL : 0 ≤ L) (hosc : 0 ≤ osc)
    (hwidth : ∀ x ∈ A, ∀ y ∈ A, |w x - w y| ≤ osc)
    (hlip : ∀ x ∈ A, ∀ y ∈ A, ∀ T ∈ A.powersetCard k,
      |f T - f (T.map (Equiv.swap x y).toEmbedding)| ≤ L * |w x - w y|) :
    smean A k (fun T => Real.exp (f T - smean A k f)) ≤
      Real.exp (k * ((1 + Real.exp (L * osc) + L * osc) *
        (L ^ 2 * (∑ x ∈ A, (w x - 1)^2) / (A.card + 1 - k : ℕ)))) := by
  let B := L * osc
  let C := 1 + Real.exp B + B
  have hB : 0 ≤ B := mul_nonneg hL hosc
  have hC : 0 ≤ C := by dsimp [C]; positivity
  induction k generalizing A f with
  | zero => simp [smean]
  | succ k ih =>
    let m := smean A (k + 1) f
    let g := revealMean A k f
    let v := L^2 * (∑ x ∈ A, (w x - 1)^2) / ((A.card + 1 - (k + 1) : ℕ) : ℝ)
    have hcard : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    have hmean (x : α) :
        smean (A.erase x) k (fun T => f (insert x T)) = g x := by
      rw [smean, expect_eq_sum_div_card]
      rfl
    have hcenter : (𝔼 x ∈ A, g x) = m := by
      simp_rw [← hmean, smean_mark_average hk, m]
    let μ : α → ℝ := fun _ => 1 / A.card
    have hμ (x : α) : 0 ≤ μ x := by dsimp [μ]; positivity
    have havg (u : α → ℝ) :
        (∑ x ∈ A, μ x * u x) = 𝔼 x ∈ A, u x := by
      rw [expect_eq_sum_div_card, ← mul_sum, one_div_mul_eq_div]
    have hnorm : ∑ x ∈ A, μ x = 1 := by
      simp [μ, nsmul_eq_mul, hcard.ne']
    have hglip (x : α) (hx : x ∈ A) (y : α) (hy : y ∈ A) :
        |g x - g y| ≤ L * |w x - w y| := revealMean_exchange A k f w L hL hx hy
          (hlip x hx y hy)
    have hjump (x : α) (hx : x ∈ A) : |g x - m| ≤ B := by
      have hid : g x - m = ∑ y ∈ A, μ y * (g x - g y) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hnorm, one_mul]
        rw [havg, hcenter]
      rw [hid]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ y ∈ A, μ y * B := by
          refine sum_le_sum fun y hy => ?_
          rw [abs_mul, abs_of_nonneg (hμ y)]
          exact mul_le_mul_of_nonneg_left
            ((hglip x hx y hy).trans (mul_le_mul_of_nonneg_left (hwidth x hx y hy) hL)) (hμ y)
        _ = _ := by rw [← sum_mul, hnorm, one_mul]
    have hvar : (∑ x ∈ A, μ x * (g x - m)^2) ≤ v := by
      have h := exposure_variance_le A μ g w L 1 hL (fun x _ => hμ x) hnorm hglip
      rw [havg g, hcenter] at h
      refine h.trans ?_
      rw [havg, expect_eq_sum_div_card, ← mul_div_assoc]
      apply div_le_div_of_nonneg_left (by positivity)
      · exact_mod_cast (show 0 < A.card + 1 - (k + 1) by omega)
      · exact_mod_cast (show A.card + 1 - (k + 1) ≤ A.card by omega)
    have hmgf : (𝔼 x ∈ A, Real.exp (g x - m)) ≤ Real.exp (C * v) := by
      rw [← havg]
      apply bounded_jump_exponential A μ (fun x => g x - m) B v hB (fun x _ => hμ x) hnorm
      · simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hnorm, one_mul, havg g, hcenter, sub_self]
      · exact hjump
      · exact hvar
    have hnext (x : α) (hx : x ∈ A) :
        smean (A.erase x) k (fun T => Real.exp (f (insert x T) - g x)) ≤
          Real.exp (k * (C * v)) := by
      have hcard' := card_erase_of_mem hx
      have hden : (A.erase x).card + 1 - k = A.card + 1 - (k + 1) := by omega
      have hsum : (∑ a ∈ A.erase x, (w a - 1)^2) ≤ ∑ a ∈ A, (w a - 1)^2 :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
      have h1 := ih (A.erase x) (by omega) (fun T => f (insert x T))
        (fun y hy z hz => hwidth y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)) ?_
      · rw [hmean] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        rw [hden]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg L)) (by positivity))
          hC) (Nat.cast_nonneg _)
      · intro y hy z hz T hT
        have hfix : Equiv.swap y z x = x :=
          Equiv.swap_apply_of_ne_of_ne (Ne.symm (mem_erase.mp hy).1) (Ne.symm (mem_erase.mp hz).1)
        rw [show insert x (T.map (Equiv.swap y z).toEmbedding) =
            (insert x T).map (Equiv.swap y z).toEmbedding by
          rw [map_insert]; simpa using congrArg (fun a => insert a (T.map (Equiv.swap y z).toEmbedding)) hfix.symm]
        apply hlip y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
        refine mem_powersetCard.mpr ⟨insert_subset hx
          ((mem_powersetCard.mp hT).1.trans (erase_subset _ _)), ?_⟩
        rw [card_insert_of_notMem (fun h => notMem_erase _ _ ((mem_powersetCard.mp hT).1 h)),
          (mem_powersetCard.mp hT).2]
    calc
      _ = 𝔼 x ∈ A, Real.exp (g x - m) *
          smean (A.erase x) k (fun T => Real.exp (f (insert x T) - g x)) := by
        rw [← smean_mark_average hk]
        apply expect_congr rfl
        intro x _
        rw [← smean_mul_left]
        apply smean_congr
        intro T _ _
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ 𝔼 x ∈ A, Real.exp (g x - m) * Real.exp (k * (C * v)) :=
        expect_le_expect fun x hx => mul_le_mul_of_nonneg_left (hnext x hx) (Real.exp_pos _).le
      _ ≤ Real.exp (C * v) * Real.exp (k * (C * v)) := by
        rw [← expect_mul]
        exact mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
      _ = _ := by
        change _ = Real.exp ((↑(k + 1) : ℝ) * (C * v))
        rw [← Real.exp_add, Nat.cast_succ]
        congr 1
        ring

end WindowTree

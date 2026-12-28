module

public import Joined.SamplingTails

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowCompare


theorem pool_switch_cut_tails {α : Type*} [DecidableEq α] {M S : Finset α}
    (hS : S ⊆ M) {k L j : ℕ} (hj : 0 < j) (hjk : j ≤ k)
    (hL : L ≤ M.card) {t : ℝ} (ht : 4 ≤ t) (hR : t^4 * k ≤ L)
    (hsize : S.card = ⌈(j : ℝ) * M.card / (k*t)⌉₊) :
    sprob M k (fun X => (j : ℝ) ≤ (X ∩ S).card) ≤ Real.exp (-(j : ℝ)/8) ∧
    sprob M L (fun Q => ((Q ∩ S).card : ℝ) ≤ t^2*j) ≤ Real.exp (-(j : ℝ)/8) := by
  have ht₀ : 0 < t := by linarith
  have ht₁ : 1 ≤ t^4 := by nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 by norm_num) ht 4]
  have hLk : k ≤ L := by
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg k) ht₁).trans hR)
  have hk : 0 < (k : ℝ) := by exact_mod_cast (hj.trans_le hjk)
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hM : 0 < (M.card : ℝ) := by exact_mod_cast (hj.trans_le (hjk.trans (hLk.trans hL)))
  let u := (j : ℝ) * M.card / (k*t)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu₀ : u ≤ S.card := by
    rw [hsize]
    exact Nat.le_ceil _
  have hu₁ : (S.card : ℝ) ≤ u+1 := by
    rw [hsize]
    exact (Nat.ceil_lt_add_one hu).le
  let μ := (k : ℝ) * S.card / M.card
  let ν := (L : ℝ) * S.card / M.card
  have hμ₀ : 0 ≤ μ := by dsimp [μ]; positivity
  have hμ : μ ≤ j/2 := by
    have h₁ : (k : ℝ) / M.card ≤ 1/4 := by
      apply (div_le_iff₀ hM).mpr
      have ht₂ : 4 ≤ t^4 := by nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 by norm_num) ht 4]
      have hL' : (L : ℝ) ≤ M.card := by exact_mod_cast hL
      nlinarith [mul_le_mul_of_nonneg_right ht₂ hk.le]
    have h₂ : (j : ℝ)/t ≤ j/4 := div_le_div_of_nonneg_left hj₀.le (by norm_num) ht
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    calc
      μ ≤ (k : ℝ) * (u+1) / M.card :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ hk.le) hM.le
      _ = j/t + k/M.card := by dsimp [u]; field_simp
      _ ≤ j/2 := by linarith
  have hν : 2 * (t^2*j) ≤ ν := by
    have hL₀ : 0 ≤ (L : ℝ) := by positivity
    have ht₂ : 2*t^2 ≤ t^3 := by
      have := mul_le_mul_of_nonneg_right (show 2 ≤ t by linarith) (sq_nonneg t)
      nlinarith
    calc
      _ = (2*t^2)*j := by ring
      _ ≤ t^3*j := mul_le_mul_of_nonneg_right ht₂ hj₀.le
      _ = (t^4*k) * u / M.card := by dsimp [u]; field_simp
      _ ≤ ν := div_le_div_of_nonneg_right (mul_le_mul hR hu₀ hu hL₀) hM.le
  have ht₂ : 1 ≤ t^2 := by nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 by norm_num) ht 2]
  have hνj : (j : ℝ) ≤ ν := by nlinarith [mul_le_mul_of_nonneg_right ht₂ hj₀.le]
  refine ⟨?_,?_⟩
  · let y := (j : ℝ) - μ
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hcy := (WindowSlices.hypergeom_chernoff hS (hLk.trans hL) (y := y) hy).1
    change sprob M k (fun X => μ + y ≤ ((X ∩ S).card : ℝ)) ≤ _ at hcy
    rw [show μ + y = j by dsimp [y]; ring] at hcy
    refine hcy.trans (Real.exp_le_exp.mpr ?_)
    change -(y^2 / (2*μ + 2*y/3)) ≤ -(j : ℝ)/8
    have hpos : 0 < 2*μ + 2*y/3 := by dsimp [y]; linarith
    have hyj : (j : ℝ)/2 ≤ y := by dsimp [y]; linarith
    have hy₂ := pow_le_pow_left₀ (show 0 ≤ (j : ℝ)/2 by positivity) hyj 2
    have hbound : 2*μ + 2*y/3 ≤ 2*j := by dsimp [y]; linarith
    have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ (j : ℝ)/8 by positivity)
    rw [show -(j : ℝ)/8 = -((j : ℝ)/8) by ring, neg_le_neg_iff, le_div_iff₀ hpos]
    nlinarith
  · let y := ν - t^2*j
    have hyv : ν/2 ≤ y := by dsimp [y]; linarith
    have hy : 0 ≤ y := by linarith
    have hcy := (WindowSlices.hypergeom_chernoff hS hL (y := y) hy).2
    change sprob M L (fun Q => ((Q ∩ S).card : ℝ) ≤ ν-y) ≤ _ at hcy
    rw [show ν-y = t^2*j by dsimp [y]; ring] at hcy
    refine hcy.trans (Real.exp_le_exp.mpr ?_)
    change -(y^2 / (2*ν)) ≤ -(j : ℝ)/8
    have hν₀ := hj₀.trans_le hνj
    have hy₂ := pow_le_pow_left₀ (show 0 ≤ ν/2 by positivity) hyv 2
    have hm := mul_le_mul_of_nonneg_right hνj hν₀.le
    rw [show -(j : ℝ)/8 = -((j : ℝ)/8) by ring, neg_le_neg_iff,
      le_div_iff₀ (by positivity : 0 < 2*ν)]
    nlinarith

end WindowCompare

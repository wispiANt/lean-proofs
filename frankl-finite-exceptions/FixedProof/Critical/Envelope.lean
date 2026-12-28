module

public import FixedProof.Critical.Share
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Bounds for the sum of the shares: at most `1 + τ (s-1)` for sum `s ≤ 1`, and at most
`1 + (8/3) τ (s-1)` or `1` for sums above 1. -/
open Finset
namespace Critical
noncomputable section
variable {ι : Type*} [Fintype ι] {L τ : ℝ} {x : ι → ℝ}

theorem sum_one [DecidableEq ι] (hι : (Fintype.card ι : ℝ) = L+1) (hL : 1 ≤ L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1) : ∑ i, share L τ (x i) ≤ 1 := by
  have p (i) := Real.rpow_pos_of_pos (hx i) τ
  have ne : (univ : Finset ι).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff]
    have : (0:ℝ) < Fintype.card ι := by rw [hι]; linarith
    exact_mod_cast this
  have P : 0 < ∑ i, x i^τ := sum_pos (fun i _ => p i) ne
  calc _ ≤ ∑ i, x i^τ / ∑ j, x j^τ := by
        refine sum_le_sum fun i _ => ?_
        unfold share
        refine div_le_div_of_nonneg_left (p i).le P ?_
        have e1 := add_sum_erase univ (fun j => x j^τ) (mem_univ i)
        have e2 := add_sum_erase univ x (mem_univ i)
        have m := power_mean (L := L) (univ.erase i) x (fun j _ => (hx j).le)
          (by rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), hι]; simp) (by linarith) h0 h1
        rw [show ∑ j ∈ univ.erase i, x j = 1 - x i by linarith] at m
        linarith
    _ = 1 := by rw [← sum_div, div_self P.ne']

theorem sum_low [DecidableEq ι] (hι : (Fintype.card ι : ℝ) = L+1) (hL : 1 ≤ L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hx : ∀ i, 0 < x i) (hs : ∑ i, x i ≤ 1) : ∑ i, share L τ (x i) ≤ 1 + τ*(∑ i, x i - 1) := by
  have hr : 0 < L+1 := by linarith
  let u : ι → ℝ := fun i => max (1/(L+1) - x i) 0
  have hu (i) : 0 ≤ u i := le_max_right _ _
  have hU : 1 - ∑ i, x i ≤ ∑ i, u i := by
    calc _ = ∑ i, (1/(L+1) - x i) := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hι]; field_simp
      _ ≤ _ := sum_le_sum fun i _ => le_max_left _ _
  rcases (sub_nonneg.mpr hs).eq_or_lt with he | he
  · have := sum_one hι hL h0 h1 hx (by linarith)
    rw [show ∑ i, x i - 1 = 0 by linarith]; linarith
  have U0 := he.trans_le hU
  set θ := (1 - ∑ i, x i) / ∑ i, u i with hθ
  have t0 : 0 ≤ θ := by positivity
  have t1 : θ ≤ 1 := (div_le_one U0).mpr hU
  have h := sum_one (x := fun i => x i + θ * u i) hι hL h0 h1 (fun i => by have := hx i; have := hu i; positivity)
    (by rw [sum_add_distrib, ← mul_sum, hθ, div_mul_cancel₀ _ U0.ne']; ring)
  have k : ∑ i, τ*(θ*u i) ≤ ∑ i, (share L τ (x i + θ*u i) - share L τ (x i)) := by
    refine sum_le_sum fun i _ => ?_
    rcases le_total (1/(L+1)) (x i) with hc | hc
    · have : u i = 0 := max_eq_right (by linarith)
      simp [this]
    · have e : u i = 1/(L+1) - x i := max_eq_left (by linarith)
      have := share_rise (L := L) (τ := τ) (x := x i) (y := x i + θ*u i) hL h1 h0 (hx i)
        (by have := mul_nonneg t0 (hu i); linarith)
        (by have : θ*u i ≤ u i := mul_le_of_le_one_left (hu i) t1
            calc _ ≤ (L+1)*(1/(L+1)) := by gcongr; linarith
              _ = 1 := by field_simp)
      linarith
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hθ, div_mul_cancel₀ _ U0.ne'] at k
  simp only [← hθ] at k
  linarith

theorem sum_high [DecidableEq ι] (hι : (Fintype.card ι : ℝ) = L+1) (hL : 1 ≤ L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hx : ∀ i, 0 < x i) (hx9 : ∀ i, x i ≤ 8/9) (hs : 1 ≤ ∑ i, x i) :
    ∑ i, share L τ (x i) ≤ 1 + 8/3*τ*(∑ i, x i - 1) := by
  have hr : 0 < L+1 := by linarith
  let u : ι → ℝ := fun i => max (x i - 1/(L+1)) 0
  have hu (i) : 0 ≤ u i := le_max_right _ _
  have hU : ∑ i, x i - 1 ≤ ∑ i, u i := by
    calc _ = ∑ i, (x i - 1/(L+1)) := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hι]; field_simp
      _ ≤ _ := sum_le_sum fun i _ => le_max_left _ _
  rcases (sub_nonneg.mpr hs).eq_or_lt with he | he
  · have := sum_one hι hL h0 h1 hx (by linarith)
    rw [← he]; linarith
  have U0 := he.trans_le hU
  set θ := (∑ i, x i - 1) / ∑ i, u i with hθ
  have t0 : 0 ≤ θ := by positivity
  have t1 : θ ≤ 1 := (div_le_one U0).mpr hU
  have low (i) (hc : 1/(L+1) ≤ x i) : 1/(L+1) ≤ x i - θ*u i := by
    have e : u i = x i - 1/(L+1) := max_eq_left (by linarith)
    have : θ*u i ≤ u i := mul_le_of_le_one_left (hu i) t1
    linarith
  have zero (i) (hc : x i ≤ 1/(L+1)) : u i = 0 := max_eq_right (by linarith)
  have h := sum_one (x := fun i => x i - θ * u i) hι hL h0 h1 (fun i => by
      rcases le_total (1/(L+1)) (x i) with hc | hc
      · exact (show 0 < 1/(L+1) by positivity).trans_le (low i hc)
      · simpa [zero i hc] using hx i)
    (by rw [sum_sub_distrib, ← mul_sum, hθ, div_mul_cancel₀ _ U0.ne']; ring)
  have k : ∑ i, (share L τ (x i) - share L τ (x i - θ*u i)) ≤ ∑ i, 8/3*τ*(θ*u i) := by
    refine sum_le_sum fun i _ => ?_
    rcases le_total (1/(L+1)) (x i) with hc | hc
    · have := share_fall (L := L) (τ := τ) (x := x i - θ*u i) (y := x i) hL h1 h0
        (by calc 1 = (L+1)*(1/(L+1)) := by field_simp
              _ ≤ _ := by gcongr; exact low i hc)
        (by have := mul_nonneg t0 (hu i); linarith) (hx9 i)
      linarith
    · simp [zero i hc]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hθ, div_mul_cancel₀ _ U0.ne'] at k
  simp only [← hθ] at k
  linarith
end
end Critical

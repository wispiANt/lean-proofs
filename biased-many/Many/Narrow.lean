module

public import Many.Series

@[expose] public section

open Finset ThreeWise
namespace EF.Tail
variable {n k r t b s m d : ℕ} {G : Family n} {x w v δ p τ : ℝ}

theorem small_bin (d s : ℕ) : bin (3*1*d/2) (s+d) ≤ (3:ℝ)^d := by
  unfold bin
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_two_pow _ _))
  norm_cast
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,← pow_mul,mul_comm d 2,pow_mul 3]
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*1*d/2*2 ≤ 3*d))
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem narrow_layer (hx : 0 ≤ x) (xl : 5*x ≤ 1/32) (xp : 0 < k → 0 < x)
    (sp : 0 < s) (tn : 0 ≤ τ)
    (h : N G m (k+s) ≤ ∑ d ∈ Icc 1 k, bin (3*1*d/2) (s+d)*(bin m k*x^d))
    (cube : s < k → N G m (k+s)*x^s ≤ 4*τ^3*bin m k) :
    N G m (k+s) ≤ 3*τ*bin m k*(1/32)^s := by
  have bn : 0 ≤ bin m k := Nat.cast_nonneg _
  have nn : 0 ≤ N G m (k+s) := Nat.cast_nonneg _
  have bound : N G m (k+s) ≤ bin m k*∑ d ∈ Icc (2*s) k, (3*x)^d := by
    apply h.trans
    have e : Icc (2*s) k = (Icc 1 k).filter fun d => 2*s ≤ d := by
      ext; simp only [mem_filter,mem_Icc];omega
    rw [e,sum_filter,mul_sum]
    apply sum_le_sum
    intro d _
    split
    · rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_right (small_bin d s) (show 0 ≤ bin m k*x^d by positivity)]
    · rw [bin,Nat.choose_eq_zero_of_lt (by omega)]
      simp
  by_cases e : s < k
  case neg =>
    rw [Icc_eq_empty_of_lt (by omega),sum_empty,mul_zero] at bound
    exact bound.trans (by positivity)
  have g := geometric (by positivity : 0 ≤ 3*x) (by linarith) (2*s) k
  have a : N G m (k+s) ≤ 2*bin m k*(9*x^2)^s := by
    rw [show 9*x^2 = (3*x)^2 by ring,← pow_mul]
    have j := mul_le_mul_of_nonneg_left g bn
    linarith only [j,mul_le_mul_of_nonneg_right bound (show 0 ≤ 1-3*x by linarith),
      mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-3*x by linarith) nn]
  have pos := xp (by omega)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos pos s)
  have ab := mul_le_mul (pow_le_pow_left₀ nn a 2) (cube e) (by positivity) (by positivity)
  have j : ((9*x^2)^s)^2 ≤ ((1/32:ℝ)^s)^3*x^s := by
    rw [← pow_mul,mul_comm s 2,pow_mul,← pow_mul (1/32:ℝ),mul_comm s 3,pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ _
    have i := pow_le_pow_left₀ (by positivity) xl 3
    linarith only [mul_le_mul_of_nonneg_right i hx,show 0 ≤ x^4 by positivity]
  linarith only [ab,mul_le_mul_of_nonneg_left j (show 0 ≤ 16*τ^3*bin m k^3 by positivity),
    show 0 ≤ τ^3*bin m k^3*((1/32:ℝ)^s)^3*x^s by positivity]

theorem narrow (hw : 0 < w) (wu : w ≤ 1) (tn : 0 ≤ τ) (wt : w*τ ≤ 4*δ) (hδ : 0 ≤ δ)
    (h : ∀ s, 0 < s → N G m (k+s) ≤ 3*τ*bin m k*(1/32)^s) :
    (∑ s ∈ Icc 1 n, N G m (k+s)*w^s) ≤ 7/8*δ*bin m k := by
  have bn : 0 ≤ bin m k := Nat.cast_nonneg _
  have a : (∑ s ∈ Icc 1 n, (1/32:ℝ)^s) ≤ 1/31 := by
    have j := geometric (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) 1 n
    rw [pow_one] at j
    linarith
  apply le_trans (b := 12*δ*bin m k*∑ s ∈ Icc 1 n, (1/32:ℝ)^s)
  · rw [mul_sum]
    apply sum_le_sum
    intro s hs
    have i : w^s ≤ w := by simpa using pow_le_pow_of_le_one hw.le wu (mem_Icc.mp hs).1
    apply (mul_le_mul (h s (mem_Icc.mp hs).1) i (by positivity) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right wt (show 0 ≤ bin m k*(1/32:ℝ)^s by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ δ*bin m k by positivity),mul_nonneg hδ bn]
end EF.Tail

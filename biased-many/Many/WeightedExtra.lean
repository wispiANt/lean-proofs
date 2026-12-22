module

-- Adapted from EF.WeightedExtra under Apache-2.0. Local dependencies.
public import Many.Ratios

@[expose] public section

-- The first two ratios follow ThreeWise.Rank.
open Finset
noncomputable section
namespace EF.Weighted
open ThreeWise (bin bin_pos count count_le Reflection)
variable {n m k i : ℕ} {q d v x : ℝ}

private theorem bin_step (hi : i < m) (hn : m ≤ n)
    (hd : d ≤ (n:ℝ)+1-m) : bin n i*d ≤ bin n (i+1)*((i:ℝ)+1) := by
  have e : bin n (i+1)*((i:ℝ)+1) = bin n i*((n:ℝ)-i) := by
    unfold bin
    rw [← Nat.cast_sub (show i ≤ n by omega)]
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith [show (i:ℝ)+1 ≤ m by exact_mod_cast hi])
    (bin_pos (by omega)).le

private theorem bin_two (hi : i+2 ≤ m) (hn : m ≤ n) (hd : d ≤ (n:ℝ)+1-m)
    (hp : 0 < d) (hv : ((m:ℝ)-1)*m ≤ v*d^2) : bin n i ≤ v * bin n (i+2) := by
  have h1 := bin_step (show i < m by omega) hn hd
  have h2 := bin_step (show i+1 < m by omega) hn hd
  rw [Nat.cast_succ] at h2
  have h3 : ((i:ℝ)+1)*((i:ℝ)+1+1) ≤ v*d^2 := by
    have hi' : (i:ℝ)+2 ≤ m := by exact_mod_cast hi
    exact (mul_le_mul (by linarith : (i:ℝ)+1 ≤ m-1) (by linarith : (i:ℝ)+1+1 ≤ m)
      (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])).trans hv
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_right h1 hp.le,
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (i:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left h3 (bin_pos (show i+2 ≤ n by omega)).le]

theorem geometric_extra {E : Family n} (hr : Reflection E k) (hk : k ≤ m)
    (hn : m ≤ n) (hd : d ≤ (n:ℝ)+1-m) (hp : 0 < d) (hv0 : 0 ≤ v)
    (hv : ((m:ℝ)-1)*m ≤ v*d^2) (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x*d)
    (i : ℕ) : (count E (k+(i+1)):ℝ) ≤ v*bin n k*x^i := by
  by_cases ht : i+1 < k
  · have b (j : ℕ) (hj : j+1 < k) : bin n (k-(j+1)-1) ≤ v*bin n k*x^j := by
      induction j with
      | zero =>
        rw [pow_zero,mul_one]
        have h := bin_two (i := k-1-1) (by omega) hn hd hp hv
        rwa [show k-1-1+2 = k by omega] at h
      | succ j ih =>
        let a := k-(j+1+1)-1
        have b := bin_step (i := a) (by unfold a; omega) hn hd
        have e : a+1 = k-(j+1)-1 := by unfold a;omega
        have c : (a:ℝ)+1 ≤ x*d :=
          le_trans (by exact_mod_cast (show a+1 ≤ m by omega)) hm
        have h1 := b.trans (mul_le_mul_of_nonneg_left c (bin_pos (by omega)).le)
        rw [e] at h1
        apply le_of_mul_le_mul_right _ hp
        rw [pow_succ]
        change bin n a * d ≤ _
        linarith only [h1,mul_le_mul_of_nonneg_right (ih (by omega)) (mul_nonneg hx hp.le)]
    exact le_trans (by unfold bin; exact_mod_cast (hr (i+1) (by omega)).1 ht) (b i ht)
  rw [(hr (i+1) (by omega)).2 (by omega),Nat.cast_zero]
  exact mul_nonneg (mul_nonneg hv0 (bin_pos (hk.trans hn)).le) (pow_nonneg hx _)

theorem reflected_ratio {E : Family n} (hq : 0 < q) (hr : Reflection E k) (hk : k ≤ m)
    (hn : m ≤ n) (hd : d ≤ (n:ℝ)+1-m) (hp : 0 < d) (hv0 : 0 ≤ v)
    (hv : ((m:ℝ)-1)*m ≤ v*d^2) (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x*d) (hlt : q*x < 1) :
    rel q E k ≤ 1+q*v/(1-q*x) := by
  have hS := S_pos hq n k
  have hh : bin n k*q^k ≤ S q n k := by
    unfold S bin
    exact single_le_sum (f := fun j => (n.choose j:ℝ)*q^j) (fun _ _ => by positivity) (by simp)
  have hg (l : ℕ) : (1-q*x)*(∑ i ∈ range l, (q*x)^i) ≤ 1 := by
    have e : (1-q*x)*(∑ i ∈ range l, (q*x)^i) = 1-(q*x)^l := by
      induction l with
      | zero => simp
      | succ l ih => rw [sum_range_succ,mul_add,ih,pow_succ];ring
    rw [e]
    exact sub_le_self _ (by positivity)
  rw [rel,div_le_iff₀ hS,layers q E (show n ≤ k+n by omega),
    show k+n+1 = k+1+n by omega,sum_range_add,add_mul,one_mul]
  apply add_le_add
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (count_le E i) (pow_nonneg hq.le i)
  apply le_trans (b := q*v*S q n k * ∑ i ∈ range n, (q*x)^i)
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [show k+1+i = k+(i+1) by omega,pow_add,pow_succ,mul_pow]
    have b := geometric_extra hr hk hn hd hp hv0 hv hx hm i
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ q^k*(q^i*q) by positivity),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ q*v*(q^i*x^i) by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left (hg n) (show 0 ≤ q*v*S q n k by positivity)]
end EF.Weighted

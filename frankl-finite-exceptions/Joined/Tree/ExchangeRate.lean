module

public import Mathlib.Order.Interval.Finset.Fin
public import Joined.LastTools.Moments
public import Joined.Tree.ShiftedExchange
public import Joined.Window.Defs

@[expose] public section

open Finset LastTools Window
open scoped BigOperators

namespace WindowTree

private def exchangeRankCoeff {m : ℕ} (x : Fin m) : ℝ := 2*(x.val : ℝ)+1-m

private theorem sum_exchangeRankCoeff (m : ℕ) : (∑ x : Fin m, exchangeRankCoeff x) = 0 := by
  have hneg (x : Fin m) : exchangeRankCoeff x.rev = -exchangeRankCoeff x := by
    have h : x.rev.val + x.val + 1 = m := by
      have hx := x.isLt
      change m - (x.val+1) + x.val + 1 = m
      omega
    have h' : (x.rev.val : ℝ)+x.val+1=m := by exact_mod_cast h
    unfold exchangeRankCoeff
    linarith
  have h := Equiv.sum_comp (Fin.revPerm (n := m)) (fun x => exchangeRankCoeff x)
  change (∑ x : Fin m, exchangeRankCoeff x.rev) = _ at h
  simp only [hneg, sum_neg_distrib] at h
  linarith

private theorem exchangeRankCoeff_bound {m : ℕ} (x : Fin m) :
    |exchangeRankCoeff x| ≤ m := by
  have h : (x.val : ℝ)+1 ≤ m := by exact_mod_cast x.isLt
  unfold exchangeRankCoeff
  rw [abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ x.val from Nat.cast_nonneg _]

private theorem rank_bit_sum {m : ℕ} (X : Row m) :
    (∑ x : Fin m, ∑ y ∈ Ioi x,
      ((if y ∈ X then (1 : ℝ) else 0) - (if x ∈ X then 1 else 0))) =
      ∑ x ∈ X, exchangeRankCoeff x := by
  let b (x : Fin m) : ℝ := if x ∈ X then 1 else 0
  change (∑ x : Fin m, ∑ y ∈ Ioi x, (b y-b x)) = _
  have hswap : (∑ x : Fin m, ∑ y ∈ Ioi x, b y) = ∑ y : Fin m, ∑ x ∈ Iio y, b y := by
    simp_rw [← filter_lt_eq_Ioi, ← filter_gt_eq_Iio, sum_filter]
    exact sum_comm
  rw [show (∑ x : Fin m, ∑ y ∈ Ioi x, (b y-b x)) =
      (∑ x : Fin m, ∑ y ∈ Ioi x, b y)-(∑ x : Fin m, ∑ y ∈ Ioi x, b x) by
    simp_rw [sum_sub_distrib], hswap]
  simp only [sum_const, nsmul_eq_mul, Fin.card_Iio, Fin.card_Ioi, ← sum_sub_distrib]
  have he (x : Fin m) :
      ((x.val : ℝ) - ((m-1-x.val : ℕ) : ℝ)) = exchangeRankCoeff x := by
    have hx := x.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [Nat.cast_one,exchangeRankCoeff]
    ring
  simp_rw [← sub_mul, he]
  simp only [b, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

/-- The expected count of straddling swaps that change a shifted test
is at most 2m√(2k). Dividing by the k(m-k) straddling pairs gives the
finite O(k⁻¹/²) estimate in §26.3(ii). -/
theorem shifted_exchange_count {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m)
    (f : Row m → ℝ)
    (hbound : ∀ X ∈ slice m k, |f X| ≤ 1)
    (hshift : ∀ X ∈ slice m k, ∀ x ∈ X, ∀ y ∉ X, x < y →
      f X ≤ f (rightShift X x y)) :
    (∑ x : Fin m, ∑ y ∈ Ioi x, smean univ k (fun X =>
      |f X - f (X.map (Equiv.swap x y).toEmbedding)|)) ≤
        2*(m : ℝ)*Real.sqrt (2*(k : ℝ)) := by
  let Z (X : Row m) := ∑ x ∈ X, exchangeRankCoeff x
  have hpoint (x y : Fin m) (hxy : y ∈ Ioi x) :
      smean univ k (fun X => |f X - f (X.map (Equiv.swap x y).toEmbedding)|) =
        2*smean univ k (fun X => f X * ((if y ∈ X then 1 else 0)-(if x ∈ X then 1 else 0))) :=
    shifted_swap_change univ k f (mem_univ _) (mem_univ _) (mem_Ioi.mp hxy)
      (fun X hX hx hy => hshift X hX x hx y hy (mem_Ioi.mp hxy))
  have hs : (∑ x : Fin m, ∑ y ∈ Ioi x, smean univ k (fun X =>
      |f X - f (X.map (Equiv.swap x y).toEmbedding)|)) =
        2*smean univ k (fun X => f X * Z X) := by
    have hh := sum_congr rfl (fun x (_ : x ∈ (univ : Finset (Fin m))) =>
      sum_congr rfl (fun y hy => hpoint x y hy))
    rw [hh]
    simp_rw [← mul_sum, ← smean_sum, ← Finset.mul_sum, rank_bit_sum]
    rfl
  rw [hs]
  have hcenter : ∑ x ∈ (univ : Row m), exchangeRankCoeff x = 0 := sum_exchangeRankCoeff m
  have hsq (x : Fin m) : exchangeRankCoeff x ^ 2 ≤ (m : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (exchangeRankCoeff_bound x) 2
  have hsum : (∑ x : Fin m, exchangeRankCoeff x ^ 2) ≤ (m : ℝ)^3 := by
    calc
      _ ≤ ∑ _x : Fin m, (m : ℝ)^2 := sum_le_sum fun x _ => hsq x
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hm₁ : (0 : ℝ) < (m : ℝ)-1 := by linarith
  have hm₀ : (0 : ℝ) < m := by linarith
  have hden := mul_pos hm₀ hm₁
  have hcoef : 0 ≤ (k : ℝ) * ((m : ℝ)-k) / (m*((m : ℝ)-1)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk')) hden.le
  have hZ : smean univ k (fun X => Z X^2) ≤ 2*(k : ℝ)*m^2 := by
    have h := smean_mul (M := (univ : Row m)) (k := k) (by simpa using hk)
      hcenter exchangeRankCoeff
    simp only [← sq, card_univ, Fintype.card_fin] at h
    change smean univ k (fun X => (∑ x ∈ X, exchangeRankCoeff x)^2) ≤ _
    rw [h]
    refine (mul_le_mul_of_nonneg_left hsum hcoef).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have h : (m : ℝ)-k ≤ 2*(m-1) := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg _]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℝ)*m^3 by positivity)]
  have hf : smean univ k (fun X => f X^2) ≤ 1 := by
    refine (smean_mono (g := fun _ => 1) (fun X hX hcard => ?_)).trans_eq
      (smean_const (by simpa using hk) _)
    have hh := hbound X (mem_powersetCard.mpr ⟨hX,hcard⟩)
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hc := expect_mul_sq_le_sq_mul_sq (slice m k) f Z
  change (smean univ k (fun X => f X * Z X))^2 ≤
    smean univ k (fun X => f X^2) * smean univ k (fun X => Z X^2) at hc
  have hlim := hc.trans (mul_le_mul hf hZ (smean_nonneg (fun _ _ _ => sq_nonneg _)) (by positivity : (0 : ℝ) ≤ 1))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
  have hnon : 0 ≤ (m : ℝ)*Real.sqrt (2*k) := by positivity
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hnon
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith


/-- Divide by the deterministic number of exchanges between the row
and its complement. If the complement has density at least `ρ`,
the expected fraction of test-changing exchanges is O(1/√k). -/
theorem shifted_exchange_probability {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hkm : k ≤ m) (ρ : ℝ) (hρ : 0 < ρ) (hd : ρ*m ≤ (m : ℝ)-k)
    (f : Row m → ℝ)
    (hbound : ∀ X ∈ slice m k, |f X| ≤ 1)
    (hshift : ∀ X ∈ slice m k, ∀ x ∈ X, ∀ y ∉ X, x < y →
      f X ≤ f (rightShift X x y)) :
    (∑ x : Fin m, ∑ y ∈ Ioi x, smean univ k (fun X =>
      |f X - f (X.map (Equiv.swap x y).toEmbedding)|)) / ((k : ℝ)*((m : ℝ)-k)) ≤
      (2*Real.sqrt 2)/(ρ*Real.sqrt k) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hmk : (0 : ℝ) < (m : ℝ)-k := (mul_pos hρ hm').trans_le hd
  have hsk := Real.sqrt_pos.mpr hk'
  calc
    _ ≤ (2*(m : ℝ)*Real.sqrt (2*(k : ℝ))) / ((k : ℝ)*((m : ℝ)-k)) :=
      div_le_div_of_nonneg_right (shifted_exchange_count hm hkm f hbound hshift) (by positivity)
    _ ≤ (2*(m : ℝ)*Real.sqrt (2*(k : ℝ))) / ((k : ℝ)*(ρ*m)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hd hk'.le)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hsk.ne', hm'.ne', hρ.ne', hk'.ne']
      nlinarith [Real.sq_sqrt hk'.le]

end WindowTree

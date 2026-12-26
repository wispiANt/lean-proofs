module

public import ChanPak.QuotientCount

@[expose] public section


/-!
Charging each division to a pair consisting of a convergent denominator u
and a remainder divided by gcd(N,u), then grouping by the pair. A dyadic
decomposition bounds each harmonic sum by the binary length.
-/
open Finset
open scoped Classical
noncomputable section
namespace ChanPak
namespace Quotients

def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, (1 : ℝ)/i

theorem dyadic (k : ℕ) : ∑ i ∈ Ico (1:ℕ) (2^k), (1 : ℝ)/i ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 < (2:ℕ)^k := by positivity
    rw [← sum_Ico_consecutive _ (show 1 ≤ 2^k from h)
      (show (2:ℕ)^k ≤ 2^(k+1) by rw [pow_succ]; omega), Nat.cast_succ]
    refine add_le_add ih ?_
    calc
      _ ≤ ∑ _i ∈ Ico ((2:ℕ)^k) (2^(k+1)), (1:ℝ) / ((2^k : ℕ) : ℝ) := by
        refine sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity) ?_
        exact Nat.cast_le.mpr (mem_Ico.mp hi).1
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show (2:ℕ)^(k+1)-2^k = 2^k by
          rw [pow_succ]; omega]
        field_simp

theorem harmonic_le {n k : ℕ} (hn : n < 2^k) : harmonicSum n ≤ k := by
  refine le_trans ?_ (dyadic k)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by positivity)
  exact fun i hi => mem_Ico.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans_lt hn⟩

theorem average {N : ℕ} (hn : 0 < N) :
    ∑ b ∈ Icc 1 N, (quotientSum N b : ℝ) ≤ 2 * N * harmonicSum N ^ 2 := by
  calc
    _ ≤ ∑ b ∈ Icc 1 N, ∑ i ∈ box N, cost N b i := by
      refine sum_le_sum fun b hb => ?_
      have s : state N b N b 0 1 := by
        left
        rw [one_mul,zero_mul,zero_add]
        exact ⟨Nat.ModEq.refl _, Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)⟩
      exact (run_le hn (by decide) (mem_Icc.mp hb).2 (by simp) s).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => nonneg _ _ _)
    _ ≤ ∑ u ∈ Icc 1 N, ∑ k ∈ Icc 1 N, 2 * (N : ℝ) * (1 / u) * (1 / k) := by
      rw [sum_comm, box, sum_product]
      exact sum_le_sum fun u hu => sum_le_sum fun k hk =>
        cost_sum hn u k (mem_Icc.mp hu).1 (mem_Icc.mp hk).1
    _ = _ := by
      rw [sq, ← mul_assoc, harmonicSum, mul_sum (Icc 1 N) _ (2 * (N : ℝ)), sum_mul]
      simp_rw [mul_sum]

theorem total_le {N k : ℕ} (hn : 0 < N) (hk : N < 2^k) :
    ∑ b ∈ Icc 1 N, quotientSum N b ≤ 2*N*k^2 := by
  have h0 : 0 ≤ harmonicSum N := sum_nonneg fun _ _ => by positivity
  have h : ∑ b ∈ Icc 1 N, (quotientSum N b : ℝ) ≤ 2 * N * (k : ℝ)^2 :=
    (average hn).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (harmonic_le hk) 2)
      (by positivity))
  exact_mod_cast h

end Quotients

open Quotients in
theorem commonDenominator {A B d : ℕ} (hb : 0 < B) (hba : B ≤ A) (had : A ≤ d * B) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ B ∧ quotientSum A b + quotientSum B b ≤
      2 * (d+1) * (1 + Nat.size A)^2 := by
  have hA := hb.trans_le hba
  have hsum : ∑ b ∈ Icc 1 B, (quotientSum A b + quotientSum B b) ≤
      ∑ _b ∈ Icc 1 B, 2 * (d+1) * (1 + Nat.size A)^2 := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hk : A < 2^(1 + Nat.size A) := Nat.size_le.mp (by omega)
    have hsub : Icc 1 B ⊆ Icc 1 A := fun i hi =>
      mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hba⟩
    have h1 := (sum_le_sum_of_subset_of_nonneg (f := quotientSum A) hsub
        fun _ _ _ => Nat.zero_le _).trans (total_le hA hk)
    refine (Nat.add_le_add h1 (total_le hb (hba.trans_lt hk))).trans ?_
    calc
      _ ≤ 2 * (d*B) * (1 + Nat.size A)^2 + 2*B*(1+Nat.size A)^2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 had)) _
      _ = _ := by ring
  obtain ⟨b,hb',h⟩ := exists_le_of_sum_le ⟨1,mem_Icc.mpr ⟨le_rfl,hb⟩⟩ hsum
  exact ⟨b,(mem_Icc.mp hb').1,(mem_Icc.mp hb').2,h⟩

end ChanPak

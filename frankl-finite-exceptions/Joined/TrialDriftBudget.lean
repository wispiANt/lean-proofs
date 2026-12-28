module

public import Joined.PairDefinitions
public import Joined.TrialSplitDrift

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem expect_square_le {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    (𝔼 x ∈ S, f x) ^ 2 ≤ 𝔼 x ∈ S, f x ^ 2 := by
  by_cases hS : S.Nonempty
  · simpa only [mul_one, one_pow, expect_const hS] using
      expect_mul_sq_le_sq_mul_sq S f (fun _ => (1 : ℝ))
  · simp [not_nonempty_iff_eq_empty.mp hS]

theorem trial_split_drift_budget {Γ Ω : Type*}
    (Z I : Finset ℤ) (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (drift : ℤ → ℤ → Γ → Ω → ℝ) (mask : ℤ → ℤ → Γ → Ω → Bool)
    (S A C K : ℝ) (q : ℤ → ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hC : 0 ≤ C) (hK : 0 < K)
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ I, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (ho : ∀ z ∈ Z, ∀ a ∈ aggregates z, (orders z a).Nonempty)
    (hd : ∀ z ∈ Z, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, drift z i a x ^ 4) ≤ (C/K)^4)
    (hp : ∀ z ∈ Z, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, if mask z i a x then (1 : ℝ) else 0) ≤ q i ^ 4) :
    |∑ z ∈ Z, ∑ i ∈ I, (baseline (z-i+1) - baseline z) *
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, if mask z i a x then drift z i a x else 0)| ≤
        64*A*C*S^2/K := by
  have hS' : 0 < S := by linarith
  let F (z i : ℤ) := 𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a,
    if mask z i a x then drift z i a x else 0
  have single (i : ℤ) (hi : i ∈ I) :
      |∑ z ∈ Z, (baseline (z-i+1) - baseline z) * F z i| ≤
        C/K*S * ((1 + i.natAbs / S) ^ 1 * q i) := by
    have hqi := (hq i hi).1
    let J := Ioc (min 0 (i-1)) (max 0 (i-1))
    have hcard : J.card ≤ 1 + i.natAbs := by
      unfold J
      rw [Int.card_Ioc]
      omega
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ Z, if z ∈ J then C/K*q i else 0 := by
        refine sum_le_sum fun z hz => ?_
        by_cases h : baseline (z-i+1) = baseline z
        · rw [h, sub_self, zero_mul, abs_zero]
          split <;> positivity
        have hz' : z ∈ J := by
          simp only [J, mem_Ioc]
          unfold baseline at h
          split_ifs at h <;> first | contradiction | omega
        have h1 : |baseline (z-i+1) - baseline z| = 1 := by
          unfold baseline at h ⊢
          split_ifs at h ⊢ <;> first | contradiction | norm_num
        rw [ite_eq_left hz', abs_mul, h1, one_mul]
        have he : F z i ^ 2 ≤ (C/K)^2 * q i ^ 2 :=
          (expect_square_le _ _).trans (trial_masked_drift_L2 _ _ _ _ _ _ (ho z hz)
            (hd z hz i hi h) (hp z hz i hi h))
        exact le_of_sq_le_sq (by rw [sq_abs, mul_pow]; exact he) (by positivity)
      _ = ((Z.filter (· ∈ J)).card : ℝ) * (C/K*q i) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (S + i.natAbs) * (C/K*q i) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hc := (card_le_card (show Z.filter (· ∈ J) ⊆ J from
          fun z hz => (mem_filter.mp hz).2)).trans hcard
        exact (show ((Z.filter (· ∈ J)).card : ℝ) ≤ 1 + i.natAbs by exact_mod_cast hc).trans
          (add_le_add hS le_rfl)
      _ = _ := by field_simp
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum single).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (trial_rank_tail_sum I S A q hS hA hq hM 1 (by decide))
    (by positivity : 0 ≤ C/K*S)).trans_eq (by ring)

end Window.Pairs

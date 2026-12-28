module

public import Joined.TrialCommonProfile

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_split_profile {Γ Ω : Type*} (S A : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) :
    let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (A*S^4/(i.natAbs : ℝ)^4)
    (∀ i : ℤ, 0 ≤ q i ∧ q i ≤ 1) ∧
      (∀ i : ℤ, q i ^ 4 * (i.natAbs : ℝ)^16 ≤ A^4*S^16) ∧
      ∀ (G : Finset Γ) (O : Γ → Finset Ω) (X Y : Γ → Ω → ℤ),
        G.Nonempty → (∀ c ∈ G, (O c).Nonempty) →
        2^16 * (𝔼 c ∈ G, 𝔼 w ∈ O c,
          (((X c w).natAbs : ℝ)^16 + ((Y c w).natAbs : ℝ)^16)) ≤ A^4*S^16 →
        ∀ i : ℤ, ∀ T ∈ ({X,Y,fun c w => X c w + Y c w} : Set (Γ → Ω → ℤ)),
          (𝔼 c ∈ G, 𝔼 w ∈ O c, |cutoffDifference (T c w) i|) ≤ q i ^ 4 := by
  intro q
  have hq := trial_common_profile S A hS hA
  refine ⟨fun i => (hq i).1,fun i => (hq i).2.1,?_⟩
  intro G O X Y hG hO hM i T ht
  have hb (t : ℤ) : |cutoffDifference t i| ≤ 1 := by
    unfold cutoffDifference baseline
    split_ifs <;> norm_num
  apply (hq i).2.2
  · exact expect_le hG fun c hc => expect_le (hO c hc) fun _ _ => hb _
  refine le_trans ?_ hM
  rw [expect_mul, mul_expect]
  refine expect_le_expect fun c _ => ?_
  rw [expect_mul, mul_expect]
  refine expect_le_expect fun w _ => ?_
  by_cases hz : cutoffDifference (T c w) i = 0
  · rw [hz,abs_zero,zero_mul]
    positivity
  have hi : i.natAbs ≤ (T c w).natAbs := by
    unfold cutoffDifference baseline at hz
    split_ifs at hz <;> first | exact (hz (sub_self _)).elim | omega
  have hu : i.natAbs ≤ 2 * max (X c w).natAbs (Y c w).natAbs := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl <;> try omega
    change i.natAbs ≤ (X c w + Y c w).natAbs at hi
    omega
  refine le_trans (mul_le_of_le_one_left (by positivity) (hb _)) ?_
  have hh : (i.natAbs : ℝ) ≤ 2 * max ((X c w).natAbs : ℝ) ((Y c w).natAbs : ℝ) := by
    exact_mod_cast hu
  refine le_trans (pow_le_pow_left₀ (by positivity) hh 16) ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ((X c w).natAbs : ℝ) ((Y c w).natAbs : ℝ) with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

end Window.Pairs

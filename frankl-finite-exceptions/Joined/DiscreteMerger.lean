module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- The strict survival sum of a finite integer law. The natural
coordinates represent offsets after subtracting a common lower clip. -/
noncomputable def naturalSurvival {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℕ) (i : ℕ) : ℝ :=
  ∑ ω, w ω * (if i < X ω then 1 else 0)

theorem natural_survival_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℕ)
    (N : ℕ) (hX : ∀ ω, X ω ≤ N) :
    (∑ i ∈ range N, naturalSurvival w X i) = ∑ ω, w ω * (X ω : ℝ) := by
  classical
  unfold naturalSurvival
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have heq : (range N).filter (fun i => i < X ω) = range (X ω) := by
    ext i
    simp only [mem_filter, mem_range]
    have hh := hX ω
    omega
  rw [heq, card_range]

/-- A finite summation formula for a test of a clipped integer law. -/
theorem natural_survival_test {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℕ)
    (N : ℕ) (hX : ∀ ω, X ω ≤ N) (f : ℕ → ℝ) :
    (∑ ω, w ω * f (X ω)) =
      (∑ ω, w ω) * f 0 +
        ∑ i ∈ range N, (f (i + 1) - f i) * naturalSurvival w X i := by
  classical
  have ht (m : ℕ) : ∑ i ∈ range m, (f (i + 1) - f i) = f m - f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  unfold naturalSurvival
  simp only [mul_sum]
  rw [sum_comm, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro ω _
  have heq : (range N).filter (fun i => i < X ω) = range (X ω) := by
    ext i
    simp only [mem_filter, mem_range]
    have h := hX ω
    omega
  have hterm (i : ℕ) : (f (i + 1) - f i) * (w ω * (if i < X ω then 1 else 0)) =
      if i < X ω then w ω * (f (i + 1) - f i) else 0 := by
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← sum_filter, heq, ← mul_sum, ht]
  ring

/-- For two conditionally independent Bernoulli trials, the increase in
the probability of success is exactly (p(1-p)). -/
theorem two_trial_success (p : ℝ) :
    (1 - (1 - p)^2) - p = p * (1 - p) := by ring

/-- The mean gain in §24.2 when the parent's survival dominates two
independent orders of each aggregate. -/
theorem merger_two_trial_mean_gain {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (u : Λ → ℝ) (J S : Ω → ℕ) (N : ℕ)
    (hJ : ∀ ω, J ω ≤ N) (hS : ∀ ω, S ω ≤ N)
    (H : ℕ → Λ → ℝ)
    (h₁ : ∀ i < N, naturalSurvival w S i = ∑ a, u a * H i a)
    (h₂ : ∀ i < N, (∑ a, u a * (1 - (1 - H i a)^2)) ≤ naturalSurvival w J i) :
    (∑ ω, w ω * (S ω : ℝ)) +
      (∑ i ∈ range N, ∑ a, u a * (H i a * (1 - H i a))) ≤
        ∑ ω, w ω * (J ω : ℝ) := by
  rw [← natural_survival_sum w S N hS, ← natural_survival_sum w J N hJ, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [h₁ i (mem_range.mp hi), ← sum_add_distrib]
  refine Eq.trans_le ?_ (h₂ i (mem_range.mp hi))
  apply sum_congr rfl
  intro a _
  ring

/-- A single crossing of equal-mean survival functions compares every
test with increasing discrete increments. The candidate capping law is
above the target before the crossing and below it after the crossing. -/
theorem convex_test_of_single_crossing {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (u : Λ → ℝ) (J : Ω → ℕ) (S : Λ → ℕ) (N cut : ℕ)
    (hJ : ∀ ω, J ω ≤ N) (hS : ∀ ω, S ω ≤ N)
    (hmass : ∑ ω, w ω = ∑ a, u a)
    (hm : ∑ ω, w ω * (J ω : ℝ) = ∑ a, u a * (S a : ℝ))
    (hleft : ∀ i < cut, naturalSurvival u S i ≤ naturalSurvival w J i)
    (hright : ∀ i, cut ≤ i → i < N → naturalSurvival w J i ≤ naturalSurvival u S i)
    (f : ℕ → ℝ) (hf : Monotone fun i => f (i + 1) - f i) :
    (∑ ω, w ω * f (J ω)) ≤ ∑ a, u a * f (S a) := by
  let Δ i := f (i + 1) - f i
  have hd : (∑ i ∈ range N, naturalSurvival w J i) =
      ∑ i ∈ range N, naturalSurvival u S i := by
    rw [natural_survival_sum w J N hJ, natural_survival_sum u S N hS]
    exact hm
  have hpoint (i : ℕ) (hi : i < N) :
      Δ i * naturalSurvival w J i - Δ i * naturalSurvival u S i ≤
        Δ cut * (naturalSurvival w J i - naturalSurvival u S i) := by
    by_cases H : i < cut
    · have hh := mul_le_mul_of_nonneg_right (hf H.le) (sub_nonneg.mpr (hleft i H))
      change Δ i * (naturalSurvival w J i - naturalSurvival u S i) ≤ _ at hh
      simpa only [mul_sub] using hh
    · have hh := mul_le_mul_of_nonpos_right (hf (le_of_not_gt H))
        (sub_nonpos.mpr (hright i (le_of_not_gt H) hi))
      change Δ i * (naturalSurvival w J i - naturalSurvival u S i) ≤ _ at hh
      simpa only [mul_sub] using hh
  have hineq := sum_le_sum (s := range N) (fun i hi => hpoint i (mem_range.mp hi))
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hd, sub_self, mul_zero] at hineq
  rw [natural_survival_test w J N hJ f, natural_survival_test u S N hS f, hmass]
  exact add_le_add_right (sub_nonpos.mp hineq) _

end WindowRanks

module

public import Joined.DiscreteMerger

@[expose] public section

open Finset

namespace WindowRanks

private theorem sum_clipped_monotone {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (X : Ω → ℕ) :
    Monotone (fun k : ℕ => ∑ ω, w ω * ((min (X ω) k : ℕ) : ℝ)) := by
  intro i j hij
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast min_le_min_left (X ω) hij) (hw ω)

private theorem bracket_clipped_mean {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (J : Ω → ℕ) (N : ℕ) (hJ : ∀ ω, J ω ≤ N) (μ : ℝ)
    (hlo : 0 ≤ μ) (hhi : μ ≤ ∑ ω, w ω * (J ω : ℝ)) :
    ∃ k ≤ N, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      (1 - θ) * (∑ ω, w ω * ((min (J ω) k : ℕ) : ℝ)) +
        θ * (∑ ω, w ω * ((min (J ω) (k + 1) : ℕ) : ℝ)) = μ := by
  let M (k : ℕ) := ∑ ω, w ω * ((min (J ω) k : ℕ) : ℝ)
  have hM : Monotone M := sum_clipped_monotone w hw J
  have hN : μ ≤ M N := by
    unfold M
    simpa only [min_eq_left (hJ _)] using hhi
  have hU : ∃ k : ℕ, μ ≤ M k := ⟨N, hN⟩
  let j := Nat.find hU
  have hj : μ ≤ M j := Nat.find_spec hU
  have hjN : j ≤ N := Nat.find_min' hU hN
  by_cases H : j = 0
  · have hMz : M 0 = 0 := by simp [M]
    rw [H, hMz] at hj
    refine ⟨0, Nat.zero_le _, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    change M 0 = μ
    exact hMz.trans (le_antisymm hj hlo).symm
  · let k := j - 1
    have hk : k + 1 = j := by dsimp [k]; omega
    have hL : M k ≤ μ := by
      have h := Nat.find_min hU (show k < j by omega)
      exact le_of_lt (lt_of_not_ge h)
    have hR : μ ≤ M (k + 1) := hk ▸ hj
    have hgap := hM (Nat.le_succ k)
    by_cases H' : M k = M (k + 1)
    · refine ⟨k, by omega, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
      change (1 - 0) * M k + 0 * M (k+1) = μ
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using le_antisymm hL (H'.symm ▸ hR)
    · have hD : 0 < M (k + 1) - M k := sub_pos.mpr (lt_of_le_of_ne hgap H')
      let θ := (μ - M k) / (M (k + 1) - M k)
      have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hL) hD.le, (div_le_one hD).mpr (by linarith only [hR])⟩
      refine ⟨k, by omega, θ, hθ, ?_⟩
      change (1 - θ) * M k + θ * M (k+1) = μ
      unfold θ
      field_simp [hD.ne']
      ring

/-- A cap obtained by independent rounding to adjacent integers.
The clipping law matches the target's mean and is smaller in convex
order when the parent law stochastically dominates the target. -/
theorem adjacent_cap_convex_order {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (u : Λ → ℝ) (J : Ω → ℕ) (S : Λ → ℕ) (N : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hu : ∀ a, 0 ≤ u a)
    (hmass : ∑ ω, w ω = ∑ a, u a)
    (hJ : ∀ ω, J ω ≤ N) (hS : ∀ a, S a ≤ N)
    (hdom : ∀ i < N, naturalSurvival u S i ≤ naturalSurvival w J i) :
    ∃ k ≤ N, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let weigh (ω : Ω × Bool) := w ω.1 * (if ω.2 then θ else 1 - θ)
      let clipped (ω : Ω × Bool) := min (J ω.1) (k + if ω.2 then 1 else 0)
      (∑ ω, weigh ω * (clipped ω : ℝ)) = (∑ a, u a * (S a : ℝ)) ∧
      ∀ f : ℕ → ℝ, Monotone (fun i => f (i + 1) - f i) →
        (∑ ω, weigh ω * f (clipped ω)) ≤ ∑ a, u a * f (S a) := by
  classical
  let μ := ∑ a, u a * (S a : ℝ)
  have hμ : 0 ≤ μ := sum_nonneg fun a _ => mul_nonneg (hu a) (Nat.cast_nonneg _)
  have hE : μ ≤ ∑ ω, w ω * (J ω : ℝ) := by
    unfold μ
    rw [← natural_survival_sum u S N hS, ← natural_survival_sum w J N hJ]
    exact sum_le_sum fun i hi => hdom i (mem_range.mp hi)
  obtain ⟨k, hk, θ, hθ, hmean⟩ := bracket_clipped_mean w hw J N hJ μ hμ hE
  let W (ω : Ω × Bool) := w ω.1 * (if ω.2 then θ else 1 - θ)
  let X (ω : Ω × Bool) := min (J ω.1) (k + if ω.2 then 1 else 0)
  have hmW : ∑ ω, W ω = ∑ a, u a := by
    rw [← hmass, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro ω _
    rw [Fintype.sum_bool]
    simp only [W, Bool.false_eq_true, ite_false, ite_true]
    ring
  have hMX : (∑ ω, W ω * (X ω : ℝ)) = μ := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, W, X, Bool.false_eq_true, ite_false, ite_true, add_zero]
    calc
      _ = ∑ ω, ((1 - θ) * (w ω * ((min (J ω) k : ℕ) : ℝ)) +
            θ * (w ω * ((min (J ω) (k + 1) : ℕ) : ℝ))) := by
        apply sum_congr rfl
        intro ω _
        ring
      _ = μ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact hmean
  have hleft (i : ℕ) (hi : i < k) : naturalSurvival W X i = naturalSurvival w J i := by
    unfold naturalSurvival
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro ω _
    rw [Fintype.sum_bool]
    have h₁ : i < min (J ω) k ↔ i < J ω := by simp [lt_min_iff, hi]
    have h₂ : i < min (J ω) (k + 1) ↔ i < J ω := by simp [lt_min_iff, show i < k + 1 by omega]
    simp only [W, X, Bool.false_eq_true, ite_false, ite_true, add_zero, h₁, h₂]
    ring
  have hright (i : ℕ) (hi : k < i) : naturalSurvival W X i = 0 := by
    unfold naturalSurvival
    apply sum_eq_zero
    intro ω _
    have h₁ : ¬ i < X ω := by
      unfold X
      have hh := min_le_right (J ω.1) (k + if ω.2 then 1 else 0)
      cases ω.2 <;> simp_all <;> omega
    simp [h₁]
  have hs₀ (i : ℕ) : 0 ≤ naturalSurvival u S i := by
    unfold naturalSurvival
    exact sum_nonneg fun a _ => mul_nonneg (hu a) (by split <;> norm_num)
  have hClip : ∀ ω, X ω ≤ N := fun ω => (min_le_left _ _).trans (hJ ω.1)
  refine ⟨k, hk, θ, hθ, hMX, ?_⟩
  intro f hf
  by_cases H : naturalSurvival u S k ≤ naturalSurvival W X k
  · apply convex_test_of_single_crossing W u X S N (k + 1) hClip hS hmW hMX _ _ f hf
    · intro i hi
      by_cases hik : i = k
      · simpa only [hik] using H
      · rw [hleft i (by omega)]
        exact hdom i (by omega)
    · intro i hi _
      rw [hright i (by omega)]
      exact hs₀ i
  · apply convex_test_of_single_crossing W u X S N k hClip hS hmW hMX _ _ f hf
    · intro i hi
      rw [hleft i hi]
      exact hdom i (by omega)
    · intro i hi _
      rcases hi.eq_or_lt with rfl | hi
      · exact le_of_not_ge H
      · rw [hright i hi]
        exact hs₀ i

end WindowRanks

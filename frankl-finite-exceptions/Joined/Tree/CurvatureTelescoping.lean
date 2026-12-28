module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

private theorem cutoff_partial_sum {N t : ℕ} (ht : t ≤ N) (F : ℕ → ℝ) :
    (∑ i ∈ range N, if i < t then F (i+1)-F i else 0) = F t - F 0 := by
  have h : (range N).filter (· < t) = range t := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, h]
  have htelescope (u : ℕ) : (∑ i ∈ range u, (F (i+1)-F i)) = F u - F 0 := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [sum_range_succ, ih]
      ring
  exact htelescope t

/-- Signed cutoff telescope around the central rank, in coordinates
starting at the bottom of the clip. -/
theorem curvature_cutoff_telescope {N t c : ℕ} (ht : t ≤ N) (hc : c ≤ N) (F : ℕ → ℝ) :
    F t - F c =
      ∑ i ∈ range N, ((if i < t then (1 : ℝ) else 0) - (if i < c then 1 else 0)) *
        (F (i+1)-F i) := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    cutoff_partial_sum ht, cutoff_partial_sum hc]
  ring

/-- The integrated cutoff drift is controlled by the sum of the
conditional drifts at the observed ranks. This form includes the
indicator multiplier from (24.6)(a). -/
theorem curvature_cutoff_drift {Ω : Type*} (S : Finset Ω) (μ : Ω → ℝ)
    (N c : ℕ) (hc : c ≤ N) (T : Ω → ℕ) (hT : ∀ x ∈ S, T x ≤ N)
    (F : Ω → ℕ → ℝ) (bound : ℕ → ℝ)
    (hdrift : ∀ i ∈ range N,
      |∑ x ∈ S, μ x * (((if i < T x then (1 : ℝ) else 0) - (if i < c then 1 else 0)) *
        (F x (i+1)-F x i))| ≤ bound i) :
    |∑ x ∈ S, μ x * (F x (T x) - F x c)| ≤ ∑ i ∈ range N, bound i := by
  have h : (∑ x ∈ S, μ x * (F x (T x) - F x c)) =
      ∑ x ∈ S, ∑ i ∈ range N,
        μ x * (((if i < T x then (1 : ℝ) else 0) - (if i < c then 1 else 0)) *
          (F x (i+1)-F x i)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [curvature_cutoff_telescope (hT x hx) hc, mul_sum]
  rw [h, sum_comm]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hdrift)

/-- Finite trial expansion at a fixed aggregate rank. The two boundary
terms record which end of the split is already forced to pass. -/
theorem curvature_trial_summation (N : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ range N, (f i - f (i+1))*g i) =
      (∑ i ∈ range N, f (i+1)*(g (i+1)-g i)) + f 0*g 0 - f N*g N := by
  have h (i : ℕ) : (f i-f (i+1))*g i =
      f (i+1)*(g (i+1)-g i) - (f (i+1)*g (i+1)-f i*g i) := by ring
  simp_rw [h, sum_sub_distrib]
  have ht := cutoff_partial_sum (N := N) (t := N) le_rfl (fun i => f i*g i)
  have he : (∑ i ∈ range N, (f (i+1)*g (i+1)-f i*g i)) = f N*g N - f 0*g 0 := by
    refine Eq.trans (sum_congr rfl ?_) ht
    intro i hi
    rw [ite_eq_left (mem_range.mp hi)]
  rw [sum_sub_distrib] at he
  rw [he]
  ring

end WindowTree

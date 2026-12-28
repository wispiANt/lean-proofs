module

public import Joined.Tree.RandomizedCap

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- The tail formula for an arbitrary test on a bounded integer-valued
random variable. -/
theorem integer_tail_test (S : Finset Ω) (μ : Ω → ℝ) (X : Ω → ℕ) (n : ℕ)
    (hX : ∀ x ∈ S, X x ≤ n) (f : ℕ → ℝ) :
    (∑ x ∈ S, μ x * f (X x)) = f 0 * (∑ x ∈ S, μ x) +
      ∑ i ∈ range n, (f (i+1)-f i) * (∑ x ∈ S.filter (fun x => i < X x), μ x) := by
  have ht (k : ℕ) : (∑ i ∈ range k, (f (i+1)-f i)) = f k - f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  have he (x : Ω) (hx : x ∈ S) : (range n).filter (· < X x) = range (X x) := by
    have h := hX x hx
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hpoint (x : Ω) (hx : x ∈ S) :
      μ x * f (X x) = f 0 * μ x +
        ∑ i ∈ range n, if i < X x then μ x * (f (i+1)-f i) else 0 := by
    rw [← sum_filter, ← mul_sum, he x hx, ht]
    ring
  rw [sum_congr rfl hpoint, sum_add_distrib, ← mul_sum, sum_comm (s := S) (t := range n)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, mul_sum]
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- Capping at adjacent integers preserves a mean selected in advance.
If the uncapped cutoff dominates the target, its capped law lies below
the target for tests with nondecreasing increments. -/
theorem randomized_cap_convex_order (S : Finset Ω) (μ : Ω → ℝ)
    (X Y : Ω → ℕ) (n cap : ℕ) (θ : ℝ) (f : ℕ → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hX : ∀ x ∈ S, X x ≤ n) (hY : ∀ x ∈ S, Y x ≤ n)
    (hdom : ∀ i ∈ range n,
      (∑ x ∈ S.filter (fun x => i < Y x), μ x) ≤ ∑ x ∈ S.filter (fun x => i < X x), μ x)
    (hmean : (1-θ)*(∑ x ∈ S, μ x * (min (X x) (cap+1) : ℕ)) +
          θ*(∑ x ∈ S, μ x * (min (X x) (cap+2) : ℕ)) = ∑ x ∈ S, μ x * Y x)
    (hf : Monotone (fun i => f (i+1)-f i)) :
    (1-θ)*(∑ x ∈ S, μ x * f (min (X x) (cap+1))) +
        θ*(∑ x ∈ S, μ x * f (min (X x) (cap+2))) ≤ ∑ x ∈ S, μ x * f (Y x) := by
  let s (i : ℕ) := ∑ x ∈ S.filter (fun x => i < X x), μ x
  let t (i : ℕ) := ∑ x ∈ S.filter (fun x => i < Y x), μ x
  let diff (i : ℕ) := (if i ≤ cap then s i else if i = cap+1 then θ*s i else 0) - t i
  have htails (i c : ℕ) :
      (∑ x ∈ S.filter (fun x => i < min (X x) c), μ x) = if i < c then s i else 0 := by
    by_cases h : i < c
    · simp [s, h]
    · simp [h]
  have hmix (i : ℕ) :
      (1-θ)*(if i < cap+1 then s i else 0) + θ*(if i < cap+2 then s i else 0) -
        t i = diff i := by
    by_cases h : i ≤ cap
    · have h₁ : i < cap+1 := by omega
      have h₂ : i < cap+2 := by omega
      simp [diff,h,h₁,h₂]
      ring
    · by_cases he : i = cap+1
      · subst i
        simp [diff]
      · have h₁ : ¬ i < cap+1 := by omega
        have h₂ : ¬ i < cap+2 := by omega
        simp [diff,h,he,h₁,h₂]
  have hcalc (g : ℕ → ℝ) :
      (1-θ)*(∑ x ∈ S, μ x * g (min (X x) (cap+1))) +
        θ*(∑ x ∈ S, μ x * g (min (X x) (cap+2))) -
        (∑ x ∈ S, μ x * g (Y x)) = ∑ i ∈ range n, (g (i+1)-g i)*diff i := by
    rw [integer_tail_test S μ (fun x => min (X x) (cap+1)) n
      (fun x hx => (min_le_left _ _).trans (hX x hx)),
      integer_tail_test S μ (fun x => min (X x) (cap+2)) n
      (fun x hx => (min_le_left _ _).trans (hX x hx)), integer_tail_test S μ Y n hY]
    simp_rw [htails]
    rw [show (1-θ)*(g 0 * (∑ x ∈ S, μ x)+
          ∑ i ∈ range n, (g (i+1)-g i)*(if i < cap+1 then s i else 0)) +
        θ*(g 0 * (∑ x ∈ S, μ x)+
          ∑ i ∈ range n, (g (i+1)-g i)*(if i < cap+2 then s i else 0)) -
        (g 0 * (∑ x ∈ S, μ x)+∑ i ∈ range n, (g (i+1)-g i)*t i) =
        (1-θ)*(∑ i ∈ range n, (g (i+1)-g i)*(if i < cap+1 then s i else 0)) +
        θ*(∑ i ∈ range n, (g (i+1)-g i)*(if i < cap+2 then s i else 0)) -
        ∑ i ∈ range n, (g (i+1)-g i)*t i by ring]
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← hmix i]
    ring
  have hzero : (∑ i ∈ range n, diff i) = 0 := by
    have h := hcalc (fun z => (z : ℝ))
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul, hmean, sub_self] at h
    exact h.symm
  obtain ⟨k, hp, hn⟩ := randomized_cap_crossing n cap s t θ hdom
    (fun i _ => sum_nonneg fun x hx => hμ x (mem_filter.mp hx).1)
  exact sub_nonpos.mp ((hcalc f).trans_le (single_crossing_tail_order n k _ diff hf hp hn hzero))

end WindowTree

module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A finite first-hit event has probability at most the terminal
square moment divided by the squared threshold. The stopped cross
term is zero for the martingale, by conditioning on each hit time. -/
theorem rounding_stopped_square_tail {Ω : Type*} [Fintype Ω]
    (w X Y : Ω → ℝ) (E : Ω → Prop) (a : ℝ) (ha : 0 < a)
    (hw : ∀ x, 0 ≤ w x) (hHit : ∀ x, E x → a ≤ |X x|)
    (hOrthog : ∑ x, w x*X x*(Y x-X x) = 0) :
    (∑ x, if E x then w x else 0) ≤ (∑ x, w x*(Y x)^2)/a^2 := by
  classical
  have hDecomp : (∑ x, w x*(Y x)^2) =
      (∑ x, w x*(X x)^2)+2*(∑ x, w x*X x*(Y x-X x))+
        (∑ x, w x*(Y x-X x)^2) := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hSq : (∑ x, w x*(X x)^2) ≤ ∑ x, w x*(Y x)^2 := by
    rw [hDecomp,hOrthog,mul_zero,add_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _))
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  rw [sum_mul]
  refine (sum_le_sum (fun x _ => ?_)).trans hSq
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_left
      (by rw [← sq_abs (X x)]; exact pow_le_pow_left₀ ha.le (hHit x hx) 2) (hw x)
  · rw [zero_mul]
    exact mul_nonneg (hw x) (sq_nonneg _)

private theorem half_geometric_prefix (N : ℕ) :
    (∑ n ∈ range N, (1/2 : ℝ)^n) = 2*(1-(1/2 : ℝ)^N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

open Classical in
/-- Summing the dyadic stopped-martingale bounds in §24.4(3)
is uniform in the number of dyadic time scales. -/
theorem rounding_dyadic_failure_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (E : ℕ → Ω → Prop) (η C : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (N : ℕ) (hw : ∀ x, 0 ≤ w x)
    (hTail : ∀ n < N, (∑ x, if E n x then w x else 0) ≤ C*Real.sqrt η*(1/2 : ℝ)^n) :
    (∑ x, if ∃ n < N, E n x then w x else 0) ≤ 2*C*Real.sqrt η := by
  classical
  have hPoint (x : Ω) : (if ∃ n < N, E n x then w x else 0) ≤
      ∑ n ∈ range N, if E n x then w x else 0 := by
    split_ifs with hx
    · obtain ⟨n,hn,hE⟩ := hx
      exact (show w x ≤ (if E n x then w x else 0) by simp [hE]).trans
        (single_le_sum (f := fun m => if E m x then w x else 0)
          (fun m _ => by split_ifs <;> simp [hw x]) (mem_range.mpr hn))
    · exact sum_nonneg fun n _ => by split_ifs <;> simp [hw x]
  calc
    _ ≤ ∑ x, ∑ n ∈ range N, if E n x then w x else 0 := sum_le_sum fun x _ => hPoint x
    _ = ∑ n ∈ range N, ∑ x, if E n x then w x else 0 := sum_comm
    _ ≤ ∑ n ∈ range N, C*Real.sqrt η*(1/2 : ℝ)^n := sum_le_sum fun n hn => hTail n (mem_range.mp hn)
    _ ≤ _ := by
      rw [← mul_sum,half_geometric_prefix]
      have hterm : 0 ≤ (1/2 : ℝ)^N := by positivity
      have hmul := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg η)) hterm
      nlinarith only [hmul]

end WindowRanks

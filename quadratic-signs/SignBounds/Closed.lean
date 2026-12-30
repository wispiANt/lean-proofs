module
public import SignBounds.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

open Finset

theorem neighbor_count (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
    a*(b-1) + b*(a-1) ≤ 4*(a+b-2) := by
  have check : ∀ x y : Fin 5, x.val*(y.val-1) + y.val*(x.val-1) ≤
      4*(x.val+y.val-2) := by decide
  exact check ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩

theorem clipped_variance {α : Type} (A : Finset α) (Y K : α → ℝ) {s t μ v : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hy : ∀ i ∈ A, 0 ≤ Y i ∧ Y i ≤ s+t*K i ∧ K i ≤ 4)
    (hm : ∑ i ∈ A, Y i = A.card*v)
    (hk : ∑ i ∈ A, max (K i-1) 0 ≤ A.card*(4*μ)) :
    ∑ i ∈ A, (Y i-v)^2 ≤ (A.card : ℝ) *
      min (v*(s+4*t-v)) (v*(s+t-v)+4*t*(s+4*t)*μ) := by
  have htop (i) (hi : i ∈ A) : Y i ≤ s+4*t := by
    obtain ⟨_,hy',hk'⟩ := hy i hi
    nlinarith
  have var : ∑ i ∈ A, (Y i-v)^2 = (∑ i ∈ A, Y i^2) - A.card*v^2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hm,
      sum_const, nsmul_eq_mul]
    ring
  rw [var, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have h := sum_le_sum (s := A) (f := fun i => Y i^2)
        (g := fun i => Y i*(s+4*t)) fun i hi => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (htop i hi) (hy i hi).1
    rw [← sum_mul, hm] at h
    linarith
  · have h := sum_le_sum (s := A) (f := fun i => Y i^2)
        (g := fun i => Y i*(s+t) + t*(s+4*t)*max (K i-1) 0) fun i hi => by
          have hm' := le_max_left (K i-1) (0:ℝ)
          have hp := le_max_right (K i-1) (0:ℝ)
          have h1 : Y i ≤ s+t+t*max (K i-1) 0 := by
            nlinarith [(hy i hi).2.1]
          nlinarith [mul_le_mul_of_nonneg_left h1 (hy i hi).1,
            mul_le_mul_of_nonneg_right (htop i hi) (mul_nonneg ht hp)]
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, hm] at h
    linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ t*(s+4*t) by positivity)]

/-- F is f divided by its conditional mean on A. -/
theorem covariance {α : Type} (A : Finset α) (F Y : α → ℝ) {s v δ B : ℝ}
    (hs : v < s) (hd : 0 ≤ δ) (hu : δ ≤ 1) (ha : 0 < A.card)
    (hw : A.card*s ≤ ∑ i ∈ A, F i * Y i)
    (hf : ∑ i ∈ A, F i = A.card) (hy : ∑ i ∈ A, Y i = A.card*v)
    (hv : (1-δ)*(∑ i ∈ A, (F i-1)^2) = A.card*δ)
    (hb : ∑ i ∈ A, (Y i-v)^2 ≤ A.card*B) :
    (s-v)^2*(1-δ) ≤ δ*B := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast ha
  have h : A.card*(s-v) ≤ ∑ i ∈ A, (F i-1)*(Y i-v) := by
    simp_rw [sub_mul, mul_sub, one_mul, sum_sub_distrib, ← sum_mul,
      sum_const, nsmul_eq_mul, hf, hy]
    linarith
  have hc := (pow_le_pow_left₀ (mul_nonneg hn.le (sub_nonneg.mpr hs.le)) h 2).trans
    (sum_mul_sq_le_sq_mul_sq A (fun i => F i-1) (fun i => Y i-v))
  have h1 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)
  rw [← mul_assoc, hv] at h1
  apply le_of_mul_le_mul_left _ (show 0 < (A.card : ℝ)^2 by positivity)
  linarith [h1.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hn.le hd))]
end QuadraticSigns

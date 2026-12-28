module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Joined.Hoeffding

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 850000 in
/-- Exponential moment on a slice, bounded by the sum of the one-label
exponential increments. The score can have either sign. -/
theorem slice_exp_bound (M k : ℕ) (hM : 0 < M) (hk : k ≤ M)
    (x : Fin M → ℝ) :
    expectation (slice M k) (fun Y => Real.exp (∑ y ∈ Y, x y)) ≤
      Real.exp ((k : ℝ)/M*(∑ y, (Real.exp (x y)-1))) := by
  classical
  let v (y : Fin M) (_ : Fin 1) := x y
  let φ (a : Fin 1 → ℝ) := Real.exp (a 0)
  have hφ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ,?_⟩
    intro a _ b _ p q hp hq hpq
    exact convexOn_exp.2 (Set.mem_univ (a 0)) (Set.mem_univ (b 0)) hp hq hpq
  have h := WindowSlices.convex_sampling M k 1 hk v φ hφ
  simp only [φ,v,Finset.sum_apply] at h
  let A : ℝ := (∑ y, Real.exp (x y))/(M : ℝ)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hA : 0 < A := by
    apply div_pos _ hM'
    exact sum_pos (fun y _ => Real.exp_pos (x y)) (Finset.univ_nonempty_iff.mpr ⟨⟨0,hM⟩⟩)
  have hProd : expectation (univ : Finset (Fin k → Fin M))
      (fun Y => Real.exp (∑ i, x (Y i))) = A^k := by
    unfold expectation A
    simp_rw [Real.exp_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (y : Fin M) => Real.exp (x y)),
      prod_const,card_univ,Fintype.card_fin,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Nat.cast_pow,div_pow]
  rw [hProd] at h
  have he : (k : ℝ)*(A-1) = (k : ℝ)/M*(∑ y, (Real.exp (x y)-1)) := by
    unfold A
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp [hM'.ne']
  have hpow : A^k = Real.exp ((k : ℝ)*Real.log A) := by
    rw [Real.exp_nat_mul,Real.exp_log hA]
  refine h.trans ?_
  rw [hpow,← he]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hA) (Nat.cast_nonneg k))

end Window.Recover

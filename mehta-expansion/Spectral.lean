module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The trace of a real resolvent is the logarithmic derivative of the
characteristic polynomial. Splitting over ℂ gives a sum over eigenvalues,
counting multiplicity, without assuming diagonalizability.
-/
public section

namespace Mehta
open Matrix Polynomial

variable {n : ℕ}

/-- Factor the shifted characteristic matrix as (I + X B)(x I − A). -/
private theorem trace_log_deriv (A B : Matrix (Fin n) (Fin n) ℝ) (x : ℝ)
    (h : B * (scalar _ x - A) = 1) (hx : A.charpoly.eval x ≠ 0) :
    B.trace = A.charpoly.derivative.eval x / A.charpoly.eval x := by
  have he : A.charpoly.comp (X + C x) =
      det (1 + (X : ℝ[X]) • B.map C) * C (A.charpoly.eval x) := by
    rw [← charpoly_sub_scalar, eval_charpoly, RingHom.map_det, ← det_mul,
      charpoly, charmatrix]
    congr 1
    change scalar _ X - C.mapMatrix (A - scalar _ x) =
      (1 + (X : ℝ[X]) • C.mapMatrix B) * C.mapMatrix (scalar _ x - A)
    rw [add_mul, one_mul, Matrix.smul_mul, ← map_mul, h, map_one,
      ← neg_sub (scalar _ x) A, map_neg, sub_neg_eq_add, add_comm, smul_one_eq_diagonal]
    rfl
  apply (eq_div_iff hx).2
  have hd := congrArg (fun p : ℝ[X] => p.derivative.eval 0) he
  simpa [derivative_comp, derivative_mul, eval_comp, derivative_det_one_add_X_smul]
    using hd.symm

private theorem re_recip_le (z : ℂ) (g : ℝ) (hg : 0 < g) (hz : g ≤ z.re) :
    (1 / z).re ≤ 1 / g := by
  have hp : 0 < z.re := hg.trans_le hz
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  have hs := sq_nonneg z.im
  have hpos : 0 < z.re * z.re + z.im * z.im := by nlinarith
  rw [div_le_div_iff₀ hpos hg]
  nlinarith

/-- Remove a single Perron root. All remaining terms cost at most 1/g. -/
private theorem trace_bound (p : ℂ[X]) (x g d : ℝ)
    (hx : x = 1 + d) (hg : 0 < g) (hd : 0 < d) (h1 : 1 ∈ p.roots)
    (hcard : p.roots.card ≤ n)
    (bound : ∀ z ∈ p.roots.erase 1, g ≤ 1 - z.re) :
    p.eval (x : ℂ) ≠ 0 ∧
    (p.derivative.eval (x : ℂ) / p.eval (x : ℂ)).re ≤ 1 / d + n / g := by
  subst x
  have hp : p ≠ 0 := by intro e; simp [e] at h1
  have he : p.eval ((↑(1 + d : ℝ)) : ℂ) ≠ 0 := by
    intro e
    have hm := (Polynomial.mem_roots hp).2 e
    rw [← Multiset.cons_erase h1, Multiset.mem_cons] at hm
    rcases hm with hm | hm
    · have hr := congrArg Complex.re hm
      simp at hr
      linarith
    · have hr := bound _ hm
      simp at hr
      linarith
  refine ⟨he, ?_⟩
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero he,
    ← Multiset.cons_erase h1, Multiset.map_cons, Multiset.sum_cons,
    Complex.add_re]
  have hfirst : (1 / ((↑(1 + d : ℝ) : ℂ) - 1)).re = 1 / d := by
    rw [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hfirst]
  apply add_le_add_right
  let f (z : ℂ) := 1 / ((↑(1 + d : ℝ) : ℂ) - z)
  change Complex.reAddGroupHom ((p.roots.erase 1).map f).sum ≤ _
  rw [map_multiset_sum, Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (1 / g) ?_).trans ?_
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    apply re_recip_le _ g hg
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [bound z hz]
  · rw [Multiset.card_map, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ hg.le
    exact_mod_cast (Multiset.card_erase_le (a := (1 : ℂ))).trans hcard

/-- The shifted inverse exists, with a trace estimate controlled by the
real parts of all characteristic roots except one copy of 1. -/
theorem resolvent (A : Matrix (Fin n) (Fin n) ℝ) (rows : ∀ i, ∑ j, A i j = 1)
    (hn : 2 ≤ n) (g d : ℝ) (hg : 0 < g) (hd : 0 < d)
    (bound : ∀ z ∈ (A.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1, g ≤ 1 - z.re) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      ((1+d) • (1 : Matrix (Fin n) (Fin n) ℝ) - A) * B = 1 ∧
      B * ((1+d) • (1 : Matrix (Fin n) (Fin n) ℝ) - A) = 1 ∧
      B.trace ≤ 1/d + n/g := by
  let p := A.charpoly.map (algebraMap ℝ ℂ)
  have h1 : 1 ∈ p.roots := by
    apply (Polynomial.mem_roots ((A.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero)).2
    rw [Polynomial.IsRoot, eval_one_map, eval_charpoly, map_one]
    suffices h : (1 - A).det = 0 by rw [h, map_zero]
    refine det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v := fun _ => 1) ?_ (i := ⟨0, by omega⟩) (one_mem _)
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    ext i
    simp [mulVec, dotProduct, rows]
  have hc : p.roots.card ≤ n := by
    refine p.card_roots'.trans (natDegree_map_le.trans ?_)
    simp [charpoly_natDegree_eq_dim]
  obtain ⟨he, ht⟩ := trace_bound p (1+d) g d rfl hg hd h1 hc bound
  have ev (q : ℝ[X]) : (q.map (algebraMap ℝ ℂ)).eval (↑(1+d : ℝ)) =
      ↑(q.eval (1+d)) := Polynomial.eval_map_apply (p := q) (algebraMap ℝ ℂ) (1+d)
  unfold p at he ht
  rw [ev] at he
  rw [derivative_map, ev, ev, ← Complex.ofReal_div, Complex.ofReal_re] at ht
  have hx : A.charpoly.eval (1+d) ≠ 0 := by exact_mod_cast he
  have hu : IsUnit (scalar (Fin n) (1+d) - A).det := by
    rw [← eval_charpoly]
    exact isUnit_iff_ne_zero.mpr hx
  rw [smul_one_eq_diagonal]
  have h := Matrix.nonsing_inv_mul _ hu
  exact ⟨_, Matrix.mul_nonsing_inv _ hu, h, (trace_log_deriv A _ _ h hx).trans_le ht⟩

end Mehta

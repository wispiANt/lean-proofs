module

public import FiskMinors.Shift
public import FiskMinors.Correlation

@[expose] public noncomputable section
open Polynomial
namespace Fisk

private theorem apply_step (b r : ℂ) (p : ℂ[X]) (d : ℕ) :
    aeval shift ((C b + C r * X) * p) seed d =
      b * aeval shift p seed d +
      r * (aeval shift p seed (d+1) + aeval shift p seed (if d=0 then 1 else d-1)) := by
  simp [shift]

theorem corr_prod (s : Multiset ℝ) (c : ℝ) (t : ℂ) (d : ℕ) :
    corr (C c * (s.map fun a => X+C a).prod) t d =
    (c:ℂ)^2 * aeval shift ((s.map fun a : ℝ => C ((a:ℂ)^2+t^2) + C ((a:ℂ)*t)*X).prod) seed d := by
  induction s using Multiset.induction_on generalizing d with
  | empty =>
    simp [corr_C, seed, mul_ite]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, corr_mul,
      Multiset.map_cons, Multiset.prod_cons, apply_step, ih, ih, ih]
    ring

theorem val_U_prod (u : ℕ → ℝ) (N : ℕ) (s : Multiset ℝ) (c : ℝ) (t : ℂ)
    (hn : (C c * (s.map fun a => X+C a).prod).natDegree ≤ N) :
    val (U u (C c * (s.map fun a => X+C a).prod)) (t^2) =
      (c:ℂ)^2 * moment u N ((s.map fun a : ℝ => C ((a:ℂ)^2+t^2) + C ((a:ℂ)*t)*X).prod) := by
  rw [val_U_of_le u _ t N hn, moment_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [corr_prod, mul_left_comm]

theorem val_U_binomial (u : ℕ → ℝ) (N n : ℕ) (hn : n ≤ N) (t : ℂ) :
    val (U u ((1+X)^n)) (t^2) = moment u N ((C (1+t^2) + C t * X)^n) := by
  have hd : (C (1:ℝ) * ((Multiset.replicate n (1:ℝ)).map fun a => X+C a).prod).natDegree ≤ N := by
    simpa [natDegree_pow] using hn
  simpa [add_comm (1 : P) X] using val_U_prod u N (Multiset.replicate n 1) 1 t hd

theorem Negative.val_sq_ne_zero {h : P} (hh : Negative h) (t : ℂ) (ht : 0 < t.re) :
    val h (t^2) ≠ 0 := by
  intro he
  obtain ⟨hi, hr⟩ := hh _ he
  rw [sq, Complex.mul_im, mul_comm t.im t.re, ← two_mul, mul_eq_zero] at hi
  have hti := (mul_eq_zero.mp (hi.resolve_left two_ne_zero)).resolve_left ht.ne'
  rw [sq, Complex.mul_re, hti, zero_mul, sub_zero] at hr
  exact (mul_pos ht ht).not_ge hr.le

theorem lift_right_half_plane (y : ℂ) (hy : 0 < y.re) :
    ∃ t : ℂ, 0 < t.re ∧ 1 + t^2 = t*y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y^2-4) (n := 2) (by decide)
  let t : ℂ := (y+z)/2
  have he : 1 + t^2 = t*y := by
    unfold t
    linear_combination hz / 4
  have hne : t ≠ 0 := by
    intro h
    simp [h] at he
  have he' : y = t⁻¹ + t := by
    apply mul_left_cancel₀ hne
    rw [← he, mul_add, mul_inv_cancel₀ hne, sq]
  refine ⟨t, ?_, he⟩
  rw [he', Complex.add_re, Complex.inv_re] at hy
  by_contra! hn
  exact hy.not_ge (add_nonpos (div_nonpos_of_nonpos_of_nonneg hn (Complex.normSq_nonneg _)) hn)

theorem Tests.moment_diag {u : ℕ → ℝ} (hu : Tests u) (N n : ℕ) (hn : n ≤ N)
    (y : ℂ) (hy : 0 < y.re) : moment u N ((X+C y)^n) ≠ 0 := by
  obtain ⟨t, ht, he⟩ := lift_right_half_plane y hy
  have hv := (hu n).val_sq_ne_zero t ht
  rw [val_U_binomial u N n hn, he, map_mul, add_comm, ← mul_add, mul_pow, ← map_pow,
    ← smul_eq_C_mul, map_smul, smul_eq_mul] at hv
  exact right_ne_zero_of_mul hv

end Fisk

module
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
open Finset
namespace Recht.Three
noncomputable section
variable {n : ℕ}

structure Phases (n : ℕ) where
  w : Fin n → Fin n → ℂ
  unit : ∀ a i, star (w a i) * w a i = 1
  ortho : ∀ i j, ∑ a, w a i * star (w a j) = if i = j then (n : ℂ) else 0

lemma phases (hn : n ≠ 0) : Nonempty (Phases n) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
  have u (i : ℕ) : star (z^i) * z^i = 1 := by
    rw [Complex.star_def,Complex.conj_mul',norm_pow,hz.norm'_eq_one hn]
    simp
  refine ⟨fun a i => (z^i.val)^a.val, fun a i => by rw [← pow_mul]; exact u _, ?_⟩
  intro i j
  simp only [star_pow,← mul_pow,Fin.sum_univ_eq_sum_range]
  rw [← star_pow]
  split
  · subst j
    rw [mul_comm (z^i.val),u]; simp
  · rename_i h
    have neq : z^i.val * star (z^j.val) ≠ 1 := by
      intro e
      apply h
      apply Fin.ext
      apply hz.pow_inj i.isLt j.isLt
      simpa only [mul_assoc,u,mul_one,one_mul] using congrArg (· * z^j.val) e
    rw [geom_sum_eq neq,mul_pow,← star_pow,pow_right_comm z _ n,pow_right_comm z _ n,
      hz.pow_eq_one]
    simp

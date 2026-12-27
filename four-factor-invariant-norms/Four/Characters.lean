module

public import UI3.Fourier
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Recht.Three
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n]

/-- The three-factor library's phases with the cyclic character law. -/
structure Cyclic (n : ℕ) [NeZero n] extends Phases n where
  add : ∀ a i j, w a (i+j) = w a i * w a j
  symm : ∀ a i, w a i = w i a

theorem cyclic_exists (n : ℕ) [NeZero n] : Nonempty (Cyclic n) := by
  have hn := NeZero.ne n
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
  have u (i : ℕ) : star (z^i) * z^i = 1 := by
    rw [Complex.star_def,Complex.conj_mul',norm_pow,hz.norm'_eq_one hn]
    simp
  refine ⟨⟨fun a i => (z^i.val)^a.val, fun a i => by rw [← pow_mul]; exact u _, ?_⟩, ?_, ?_⟩
  · intro i j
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
  · intro a i j
    dsimp
    have h (k : ℕ) : z^(k%n) = z^k := by
      conv_rhs => rw [← Nat.mod_add_div k n,pow_add,pow_mul,hz.pow_eq_one,one_pow,mul_one]
    rw [Fin.val_add,h,pow_add,mul_pow]
  · intro a i
    exact pow_right_comm z i.val a.val

namespace Cyclic
variable (p : Cyclic n)

lemma zero (a : Fin n) : p.w a 0 = 1 := by
  have e := p.add a 0 0
  rw [zero_add] at e
  have h := congrArg (fun t => star (p.w a 0) * t) e
  simpa only [← mul_assoc,p.unit,one_mul] using h.symm

lemma sub (a i j : Fin n) : p.w a (i-j) = p.w a i * star (p.w a j) := by
  conv_rhs => rw [← sub_add_cancel i j,p.add,mul_assoc,mul_comm (p.w a j),p.unit,mul_one]

end Cyclic
end
end UI4

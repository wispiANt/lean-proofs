module

public import TreeSwitchZero.Transport

@[expose] public section


/-! Integer lists for the rational labels in local visibility certificates.
Coefficients start with the constant term. For a monic polynomial the
leading coefficient is implicit. -/
namespace TreeSwitchZero.Visibility
open Polynomial

noncomputable def monicPoly : List ℤ → ℚ[X]
  | [] => 1
  | c :: cs => X * monicPoly cs + C (c : ℚ)

theorem monicPoly_spec (cs : List ℤ) :
    (monicPoly cs).Monic ∧ (monicPoly cs).natDegree = cs.length := by
  induction cs with
  | nil => simp [monicPoly]
  | cons c cs ih =>
    have hd : (X * monicPoly cs).natDegree = cs.length + 1 := by
      rw [natDegree_mul X_ne_zero ih.1.ne_zero, ih.2, natDegree_X, add_comm]
    have lt : (C (c : ℚ)).natDegree < (X * monicPoly cs).natDegree := by simp [hd]
    rw [monicPoly, natDegree_add_eq_left_of_natDegree_lt lt, hd]
    exact ⟨(monic_X.mul ih.1).add_of_left (degree_lt_degree lt), rfl⟩

theorem monicPoly_injective : Function.Injective monicPoly := by
  intro cs ds h
  have len := congrArg Polynomial.natDegree h
  rw [(monicPoly_spec cs).2, (monicPoly_spec ds).2] at len
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all
  | cons c cs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have eq := congrArg (eval 0) h
      simp only [monicPoly, eval_add, eval_mul, eval_X, zero_mul, zero_add, eval_C] at eq
      have : c = d := by exact_mod_cast eq
      subst d
      rw [monicPoly, monicPoly] at h
      exact congrArg _ (ih (mul_left_cancel₀ X_ne_zero (add_right_cancel h)) (by simpa using len))

end TreeSwitchZero.Visibility

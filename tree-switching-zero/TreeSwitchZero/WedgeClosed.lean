module

public import TreeSwitchZero.WedgeCofactor

@[expose] public section


/-! The cofactor divergence is zero for closed rows. For each
differentiated row exchange its column with the free row's column. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix Finset Equiv
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J] [DecidableEq J]

theorem cofactor_closed (e : J → V) (M : Matrix J J (RatFun V)) (r : J)
    (closed : ∀ j, j ≠ r → ∀ i k, deriv (e i) (M j k) = deriv (e k) (M j i)) :
    div e (cofactor M r) = 0 := by
  rw [div_cofactor_sum]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  have ne := (mem_erase.mp hj).1
  refine sum_ninvolution (fun σ : Perm J => σ * swap j r) ?_ ?_ (fun _ => mem_univ _) ?_
  · intro σ
    have same : (∏ k ∈ (univ.erase r).erase j, M k ((σ * swap j r) k)) =
        ∏ k ∈ (univ.erase r).erase j, M k (σ k) := by
      apply prod_congr rfl
      intro k hk
      obtain ⟨a,b⟩ := mem_erase.mp hk
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne a (mem_erase.mp b).1]
    rw [same, Perm.mul_apply, Perm.mul_apply, swap_apply_left,swap_apply_right,
      closed j ne (σ r) (σ j),map_mul,Perm.sign_swap ne]
    simp
  · intro σ _ h
    have a := congrArg (fun f : Perm J => f j) h
    exact ne (σ.injective (by simpa using a.symm))
  · intro σ
    rw [mul_assoc,swap_mul_self,mul_one]

end
end TreeSwitchZero.Residue.Forms

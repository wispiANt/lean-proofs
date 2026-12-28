module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Joined.WindowMerge.MergeOrientation

@[expose] public section

open scoped BigOperators

namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

noncomputable section

/-- The simultaneous permutations of all marked triples, fixing
the positions that do not belong to a marked triple. -/
def markedTriplePermutation {n : ℕ} {O : Type*}
    (σ : Fin n → Equiv.Perm (Fin 3)) : Equiv.Perm ((Fin n × Fin 3) ⊕ O) :=
  Equiv.sumCongr {
    toFun := fun ij => (ij.1, σ ij.1 ij.2)
    invFun := fun ij => (ij.1, (σ ij.1).symm ij.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
  } (Equiv.refl O)

/-- The average of the conditional orientation laws over a uniform reference
order is the density evaluated on that same reference order. -/
theorem triple_orientation_averaging {O Λ : Type*} [Fintype O] [Fintype Λ] [DecidableEq O] [DecidableEq Λ]
    (n : ℕ) (v : Λ → ℝ) (κ s t : ℝ)
    (F : (((Fin n × Fin 3) ⊕ O) ≃ Λ) → ℝ) :
    let P := (Fin n × Fin 3) ⊕ O
    let W (e : P ≃ Λ) (i : Fin n) :=
      mergeOrientationMass κ s (s+t)
        (v (e (.inl (i, 0)))) (v (e (.inl (i, 1)))) (v (e (.inl (i, 2))))
    (𝔼 e : P ≃ Λ,
      ∑ σ : Fin n → Equiv.Perm (Fin 3),
        F ((markedTriplePermutation σ).trans e) *
          ∏ i, W ((markedTriplePermutation σ).trans e) i) =
      𝔼 e : P ≃ Λ,
        F e * ∏ i,
          (1-κ*(s*(v (e (.inl (i, 0)))-v (e (.inl (i, 2))))+
            t*(v (e (.inl (i, 1)))-v (e (.inl (i, 2)))))) := by
  intro P W
  rw [Finset.expect_sum_comm]
  have hr (σ : Fin n → Equiv.Perm (Fin 3)) :
      (𝔼 e : P ≃ Λ,
        F ((markedTriplePermutation σ).trans e) *
          ∏ i, W ((markedTriplePermutation σ).trans e) i) =
        𝔼 e : P ≃ Λ, F e*∏ i, W e i := by
    apply Fintype.expect_equiv
      (Equiv.equivCongr (markedTriplePermutation σ).symm (Equiv.refl Λ))
    intro e
    rfl
  simp_rw [hr]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  norm_num
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun e _ => ?_
  simp only [W, merge_orientation_mass, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hne : (6:ℝ)^n ≠ 0 := by positivity
  push_cast
  field_simp
  norm_num [Nat.factorial_succ]
  ring

end
end WindowMerge

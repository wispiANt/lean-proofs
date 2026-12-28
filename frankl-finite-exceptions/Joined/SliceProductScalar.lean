module

public import Joined.SliceScalar

@[expose] public section

open Finset Last.Lev
open scoped BigOperators

namespace WindowSlices

private noncomputable def kernelMap {m k : ℕ}
    (M : fullSlice m k → fullSlice m k → ℝ) :
    E (univ : Finset (Fin m)) k →ₗ[ℝ] E (univ : Finset (Fin m)) k where
  toFun f := WithLp.toLp ((2 : ℕ) : ENNReal) fun X => ∑ Y, M X Y * f Y
  map_add' f g := by
    ext X
    change (∑ Y, M X Y * (f Y + g Y)) = ∑ Y, M X Y * f Y + ∑ Y, M X Y * g Y
    simp only [mul_add,sum_add_distrib]
  map_smul' a f := by
    ext X
    change (∑ Y, M X Y * (a * f Y)) = a * ∑ Y, M X Y * f Y
    rw [mul_sum]
    exact sum_congr rfl fun Y _ => by ring

private theorem kernel_commutes {m k : ℕ} (M : fullSlice m k → fullSlice m k → ℝ)
    (hM : ∀ e X Y, M (mapSlice e X) (mapSlice e Y) = M X Y)
    (e : Equiv.Perm (Fin m)) (f : E (univ : Finset (Fin m)) k) :
    kernelMap M (slicePull e f) = slicePull e (kernelMap M f) := by
  ext X
  change (∑ Y, M X Y * f (mapSlice e Y)) = ∑ Y, M (mapSlice e X) Y * f Y
  exact Fintype.sum_equiv (slicePerm e) _ _ fun Y => by
    change M X Y * f (mapSlice e Y) = M (mapSlice e X) (mapSlice e Y) * f (mapSlice e Y)
    rw [hM]

private theorem kernel_scalar {m k : ℕ} (M : fullSlice m k → fullSlice m k → ℝ)
    (hM : ∀ e X Y, M (mapSlice e X) (mapSlice e Y) = M X Y) :
    ∃ c : ℕ → ℝ, ∀ j (f : E (univ : Finset (Fin m)) k), f ∈ L univ k j →
      kernelMap M f = c j • f :=
  slice_equivariant_scalar _ (slice_equivariant_symmetric _ (kernel_commutes M hM))
    (kernel_commutes M hM)

private noncomputable def kernelScalar {m k : ℕ} (M : fullSlice m k → fullSlice m k → ℝ)
    (hM : ∀ e X Y, M (mapSlice e X) (mapSlice e Y) = M X Y) (i : ℕ) : ℝ :=
  (kernel_scalar M hM).choose i

/-- A function on two slices whose sections have the specified degrees. -/
def hasBidegree {m k n l : ℕ} (i j : ℕ)
    (f : fullSlice m k → fullSlice n l → ℝ) : Prop :=
  (∀ Y, WithLp.toLp ((2 : ℕ) : ENNReal) (fun X => f X Y) ∈ L (univ : Finset (Fin m)) k i) ∧
  ∀ X, WithLp.toLp ((2 : ℕ) : ENNReal) (f X) ∈ L (univ : Finset (Fin n)) l j

/-- A kernel invariant under both label permutation actions is scalar on each bidegree. -/
theorem slice_product_kernel_scalar {m k n l : ℕ}
    (K : fullSlice m k → fullSlice n l → fullSlice m k → fullSlice n l → ℝ)
    (hK₁ : ∀ e X Y X' Y', K (mapSlice e X) Y (mapSlice e X') Y' = K X Y X' Y')
    (hK₂ : ∀ e X Y X' Y', K X (mapSlice e Y) X' (mapSlice e Y') = K X Y X' Y') :
    ∀ i j : ℕ, ∃ c : ℝ, ∀ f : fullSlice m k → fullSlice n l → ℝ,
      hasBidegree i j f → ∀ X Y, (∑ X', ∑ Y', K X Y X' Y' * f X' Y') = c * f X Y := by
  intro i j
  let M (Y Y' : fullSlice n l) (X X' : fullSlice m k) := K X Y X' Y'
  have hM (Y Y' : fullSlice n l) (e : Equiv.Perm (Fin m)) (X X' : fullSlice m k) :
      M Y Y' (mapSlice e X) (mapSlice e X') = M Y Y' X X' := hK₁ e X Y X' Y'
  let C (Y Y' : fullSlice n l) := kernelScalar (M Y Y') (hM Y Y') i
  have hC (e : Equiv.Perm (Fin n)) (Y Y' : fullSlice n l) :
      C (mapSlice e Y) (mapSlice e Y') = C Y Y' := by
    have h : M (mapSlice e Y) (mapSlice e Y') = M Y Y' := by
      funext X X'
      exact hK₂ e X Y X' Y'
    have hc : ∀ (M₁ M₂ : fullSlice m k → fullSlice m k → ℝ)
      (h₁ : ∀ e X X', M₁ (mapSlice e X) (mapSlice e X') = M₁ X X')
      (h₂ : ∀ e X X', M₂ (mapSlice e X) (mapSlice e X') = M₂ X X'),
      M₁ = M₂ → kernelScalar M₁ h₁ i = kernelScalar M₂ h₂ i := by
      intro M₁ M₂ h₁ h₂ he
      subst M₂
      rfl
    exact hc _ _ _ _ h
  obtain ⟨μ,hμ⟩ := kernel_scalar C hC
  refine ⟨μ j, fun f hf X Y => ?_⟩
  rw [sum_comm]
  calc
    _ = ∑ Y', C Y Y' * f X Y' := by
      refine sum_congr rfl fun Y' _ => ?_
      exact congrArg (fun v : E (univ : Finset (Fin m)) k => v X)
        ((kernel_scalar (M Y Y') (hM Y Y')).choose_spec i _ (hf.1 Y'))
    _ = _ := congrArg (fun v : E (univ : Finset (Fin n)) l => v Y) (hμ j _ (hf.2 X))

end WindowSlices

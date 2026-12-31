module
public import AsymmetricCovering.LiuRestriction

/-! Simultaneously solve the two linear equations on most supports. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset
open scoped Classical
noncomputable section
variable {K V W I X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype K] [Fintype W] [Fintype I]
  [AddCommGroup X] [Module K X]
  {D : I → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
  (P : ∀ i, D i →ₗ[K] X) (J : ∀ i, D i →ₗ[K] V)

/-- The finite exceptional set bound is meaningful even for q = 2. -/
theorem solve_supports [Finite V] [∀ i, Module.Finite K (D i)] [Module.Finite K W]
    (hj : ∀ i, Function.Injective (J i))
    (hk : ∀ i, Module.finrank K W = Module.finrank K (LinearMap.ker (P i))) :
    ∃ (C : V →ₗ[K] W) (B : Finset I), B.card * (Fintype.card K - 1) ≤ Fintype.card I ∧
      ∀ i ∉ B, ∀ x ∈ LinearMap.range (P i), ∀ c : W,
        ∃ u : D i, P i u = x ∧ C (J i u) = c := by
  let A := fun i => LinearEquiv.ofFinrankEq W (LinearMap.ker (P i)) (hk i)
  let e := fun i => (J i).comp (((LinearMap.ker (P i)).subtype).comp (A i).toLinearMap)
  have he (i : I) : Function.Injective (e i) := by
    intro x y h
    exact (A i).injective (Subtype.ext (hj i h))
  obtain ⟨C,hC⟩ := random_restriction e he
  refine ⟨C,_,hC,?_⟩
  intro i hi x hx c
  have good : Function.Bijective (C.comp (e i)) := by
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨w,hw⟩ := good.2 (c - C (J i u))
  have h0 : P i (A i w) = 0 := (A i w).property
  change C (J i (A i w)) = _ at hw
  exact ⟨(A i w : D i) + u,by rw [map_add,h0,zero_add],
    by rw [map_add,map_add,hw,sub_add_cancel]⟩

end
end AsymmetricCovering.Liu

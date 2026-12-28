module

public import Joined.LastTools.Slice
public import Joined.SliceProductScalar

@[expose] public section

open Finset Last.Lev LastTools
open scoped BigOperators InnerProductSpace

namespace WindowSlices

abbrev productSliceSpace (m k n l : ℕ) :=
  EuclideanSpace ℝ (fullSlice m k × fullSlice n l)

/-- The subspace of functions whose sections have the prescribed degrees. -/
def productDegree (m k n l i j : ℕ) : Submodule ℝ (productSliceSpace m k n l) where
  carrier := {f | hasBidegree i j (fun X Y => f (X,Y))}
  zero_mem' := by
    constructor
    · intro Y
      exact Submodule.zero_mem _
    · intro X
      exact Submodule.zero_mem _
  add_mem' {f g} hf hg := by
    constructor
    · intro Y
      exact Submodule.add_mem _ (hf.1 Y) (hg.1 Y)
    · intro X
      exact Submodule.add_mem _ (hf.2 X) (hg.2 X)
  smul_mem' a f hf := by
    constructor
    · intro Y
      exact Submodule.smul_mem _ a (hf.1 Y)
    · intro X
      exact Submodule.smul_mem _ a (hf.2 X)

/-- Pullback under independent permutations in the two parts. -/
def productSlicePull {m k n l : ℕ} (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) :
    productSliceSpace m k n l →ₗ[ℝ] productSliceSpace m k n l where
  toFun f := WithLp.toLp ((2 : ℕ) : ENNReal) fun Z => f (mapSlice e Z.1,mapSlice d Z.2)
  map_add' f g := rfl
  map_smul' a f := rfl

private def productSlicePerm {m k n l : ℕ} (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) :
    Equiv.Perm (fullSlice m k × fullSlice n l) := Equiv.prodCongr (slicePerm e) (slicePerm d)

private def productSliceIsometry {m k n l : ℕ} (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) :
    productSliceSpace m k n l →ₗᵢ[ℝ] productSliceSpace m k n l where
  toLinearMap := productSlicePull e d
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv (productSlicePerm e d) _ _ (fun _ => rfl)

theorem product_bidegree_invariant {m k n l i j : ℕ}
    (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n))
    {x : productSliceSpace m k n l} (hx : x ∈ productDegree m k n l i j) :
    productSlicePull e d x ∈ productDegree m k n l i j := by
  constructor
  · intro Y
    exact slice_degree_invariant e (hx.1 (mapSlice d Y))
  · intro X
    exact slice_degree_invariant d (hx.2 (mapSlice e X))

/-- The scalar-action assertion for an equivariant endomorphism of a product of slices. -/
theorem product_slice_equivariant_scalar {m k n l : ℕ}
    (T : productSliceSpace m k n l →ₗ[ℝ] productSliceSpace m k n l)
    (hT : ∀ (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) (v : productSliceSpace m k n l),
      T (productSlicePull e d v) = productSlicePull e d (T v)) :
    ∀ i j : ℕ, ∃ c : ℝ, ∀ f ∈ productDegree m k n l i j, T f = c • f := by
  classical
  let b := EuclideanSpace.basisFun (fullSlice m k × fullSlice n l) ℝ
  let K (X : fullSlice m k) (Y : fullSlice n l) (X' : fullSlice m k) (Y' : fullSlice n l) :=
    T (b (X',Y')) (X,Y)
  have hb (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) (Z : fullSlice m k × fullSlice n l) :
      productSlicePull e d (b (productSlicePerm e d Z)) = b Z := by
    ext W
    change b (productSlicePerm e d Z) (productSlicePerm e d W) = b Z W
    simp only [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have he : productSlicePerm e d Z = productSlicePerm e d W ↔ Z = W :=
      (productSlicePerm e d).injective.eq_iff
    simp [he, eq_comm]
  have hc (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n))
      (X X' : fullSlice m k) (Y Y' : fullSlice n l) :
      K (mapSlice e X) (mapSlice d Y) (mapSlice e X') (mapSlice d Y') = K X Y X' Y' := by
    have h := congrArg (fun v : productSliceSpace m k n l => v (X,Y))
      (hT e d (b (productSlicePerm e d (X',Y'))))
    rw [hb] at h
    exact h.symm
  have hid {a b : ℕ} (W : fullSlice a b) : mapSlice (Equiv.refl _) W = W := by
    apply Subtype.ext
    change W.val.map (Function.Embedding.refl _) = W.val
    simp
  have h₁ (e : Equiv.Perm (Fin m)) (X Y X' Y') :
      K (mapSlice e X) Y (mapSlice e X') Y' = K X Y X' Y' := by
    exact (congrArg₂ (fun A B => K (mapSlice e X) A (mapSlice e X') B)
      (hid Y).symm (hid Y').symm).trans (hc e (Equiv.refl _) X X' Y Y')
  have h₂ (d : Equiv.Perm (Fin n)) (X Y X' Y') :
      K X (mapSlice d Y) X' (mapSlice d Y') = K X Y X' Y' := by
    exact (congrArg₂ (fun A B => K A (mapSlice d Y) B (mapSlice d Y'))
      (hid X).symm (hid X').symm).trans (hc (Equiv.refl _) d X X' Y Y')
  intro i j
  obtain ⟨c,hs⟩ := slice_product_kernel_scalar K h₁ h₂ i j
  refine ⟨c, fun f hf => ?_⟩
  ext ⟨X,Y⟩
  have hsum : (∑ Z, f Z * T (b Z) (X,Y)) = T f (X,Y) := by
    have he := congrArg (fun v : productSliceSpace m k n l => T v (X,Y)) (b.sum_repr f)
    simpa only [EuclideanSpace.basisFun_repr, b, map_sum,map_smul, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply,smul_eq_mul] using he
  change T f (X,Y) = c * f (X,Y)
  rw [← hsum, Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun X' _ => sum_congr rfl fun Y' _ => ?_)
    (hs (fun X Y => f (X,Y)) hf X Y)
  exact mul_comm _ _

private theorem product_projection_equivariant {m k n l : ℕ}
    (W : Submodule ℝ (productSliceSpace m k n l))
    (inv : ∀ e d (x : productSliceSpace m k n l), x ∈ W → productSlicePull e d x ∈ W)
    (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) (x : productSliceSpace m k n l) :
    W.starProjection (productSlicePull e d x) = productSlicePull e d (W.starProjection x) := by
  have hmap : W.map (productSlicePull e d) = W := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact inv e d y hy
    · intro y hy
      refine ⟨productSlicePull e.symm d.symm y, inv _ _ _ hy, ?_⟩
      ext Z
      change y ((productSlicePerm e d).symm (productSlicePerm e d Z)) = y Z
      rw [Equiv.symm_apply_apply]
  have h := (productSliceIsometry e d).map_starProjection W x
  change productSlicePull e d (W.starProjection x) =
    (W.map (productSlicePull e d)).starProjection (productSlicePull e d x) at h
  have hcongr {U U' : Submodule ℝ (productSliceSpace m k n l)} (he : U = U')
      (v : productSliceSpace m k n l) : U.starProjection v = U'.starProjection v := by
    subst U'
    rfl
  exact (h.trans (hcongr hmap (productSlicePull e d x))).symm

/-- Irreducibility of a bidegree for the independent permutation actions. -/
theorem product_bidegree_irreducible {m k n l i j : ℕ}
    (W : Submodule ℝ (productSliceSpace m k n l)) (hW : W ≤ productDegree m k n l i j)
    (inv : ∀ e d (x : productSliceSpace m k n l), x ∈ W → productSlicePull e d x ∈ W) :
    W = ⊥ ∨ W = productDegree m k n l i j := by
  classical
  let T := W.starProjection.toLinearMap
  have hc (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) (x : productSliceSpace m k n l) :
      T (productSlicePull e d x) = productSlicePull e d (T x) :=
    product_projection_equivariant W inv e d x
  obtain ⟨μ,hμ⟩ := product_slice_equivariant_scalar T hc i j
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  have hex : ∃ x ∈ W, x ≠ 0 := by
    by_contra! hz
    exact hbot (le_antisymm (fun x hx => by simpa only [Submodule.mem_bot] using hz x hx) bot_le)
  obtain ⟨x,hx,hx0⟩ := hex
  have hx' : T x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have hμx := hμ x (hW hx)
  rw [hx'] at hμx
  have hμ1 : μ = 1 := by
    have hz : (μ - 1) • x = 0 := by rw [sub_smul,one_smul,← hμx,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx0)
  refine Or.inr (le_antisymm hW fun y hy => ?_)
  have hh := hμ y hy
  rw [hμ1,one_smul] at hh
  exact Submodule.starProjection_eq_self_iff.mp hh

/-- Distinct bidegrees are orthogonal in the product slice. -/
theorem product_bidegrees_orthogonal {m k n l i j i' j' : ℕ}
    (hij : (i,j) ≠ (i',j')) {f g : productSliceSpace m k n l}
    (hf : f ∈ productDegree m k n l i j) (hg : g ∈ productDegree m k n l i' j') :
    ⟪f,g⟫_ℝ = 0 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  by_cases hi : i = i'
  · have hj : j ≠ j' := fun h => hij (Prod.ext hi h)
    apply sum_eq_zero
    intro X _
    have hz := L_orth hj (hf.2 X) (hg.2 X)
    rw [PiLp.inner_apply] at hz
    exact hz
  · rw [sum_comm]
    apply sum_eq_zero
    intro Y _
    have hz := L_orth hi (hf.1 Y) (hg.1 Y)
    rw [PiLp.inner_apply] at hz
    exact hz

/-- The action of a pair of label permutations on one bidegree. -/
noncomputable def productDegreePull {m k n l i j : ℕ}
    (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) :
    productDegree m k n l i j →ₗ[ℝ] productDegree m k n l i j where
  toFun x := ⟨productSlicePull e d x.val, product_bidegree_invariant e d x.property⟩
  map_add' x y := Subtype.ext (map_add (productSlicePull e d) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (productSlicePull e d) a x.val)

/-- Equivariant maps between two different bidegrees vanish. -/
theorem product_bidegrees_nonisomorphic {m k n l i j i' j' : ℕ}
    (hij : (i,j) ≠ (i',j'))
    (F : productDegree m k n l i j →ₗ[ℝ] productDegree m k n l i' j')
    (hF : ∀ e d (x : productDegree m k n l i j),
      F (productDegreePull e d x) = productDegreePull e d (F x)) : F = 0 := by
  classical
  let U := productDegree m k n l i j
  let V := productDegree m k n l i' j'
  let T := V.subtype ∘ₗ F ∘ₗ U.orthogonalProjectionOnto.toLinearMap
  have hT (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) (x : productSliceSpace m k n l) :
      T (productSlicePull e d x) = productSlicePull e d (T x) := by
    have he : U.orthogonalProjectionOnto (productSlicePull e d x) =
        productDegreePull e d (U.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      exact product_projection_equivariant U (fun e d x hx => product_bidegree_invariant e d hx) e d x
    simp only [T,LinearMap.comp_apply,Submodule.coe_subtype,ContinuousLinearMap.coe_coe,he,hF]
    rfl
  obtain ⟨μ,hμ⟩ := product_slice_equivariant_scalar T hT i j
  ext x : 1
  have hp : U.orthogonalProjectionOnto (x : productSliceSpace m k n l) = x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hz : (F x : productSliceSpace m k n l) = μ • x.val := by
    simpa only [T,LinearMap.comp_apply,Submodule.coe_subtype,ContinuousLinearMap.coe_coe,hp]
      using hμ x.val x.property
  have hh := product_bidegrees_orthogonal (Ne.symm hij) (F x).property
    (Submodule.smul_mem U μ x.property)
  rw [← hz,inner_self_eq_zero] at hh
  exact Subtype.ext hh

/-- The product of two admissible degrees gives a nonzero bidegree. -/
theorem product_bidegree_nonzero {m k n l i j : ℕ}
    (hk : k ≤ m) (hl : l ≤ n) (hi : i ≤ min k (m-k)) (hj : j ≤ min l (n-l)) :
    productDegree m k n l i j ≠ ⊥ := by
  classical
  let U := L (univ : Finset (Fin m)) k i
  let V := L (univ : Finset (Fin n)) l j
  have hn {E' : Type} [AddCommGroup E'] [Module ℝ E'] (W : Submodule ℝ E') (hW : W ≠ ⊥) :
      ∃ f ∈ W, f ≠ 0 := by
    by_contra! h
    exact hW (le_antisymm (fun f hf => by simpa only [Submodule.mem_bot] using h f hf) bot_le)
  obtain ⟨f,hf,hf0⟩ := hn U (slice_degree_nonzero hk hi)
  obtain ⟨g,hg,hg0⟩ := hn V (slice_degree_nonzero hl hj)
  have hcoord {a b : ℕ} (v : E (univ : Finset (Fin a)) b) (hv : v ≠ 0) :
      ∃ X : fullSlice a b, v X ≠ 0 := by
    by_contra! h
    exact hv (by ext X; exact h X)
  obtain ⟨X,hX⟩ := hcoord f hf0
  obtain ⟨Y,hY⟩ := hcoord g hg0
  let w : productSliceSpace m k n l := WithLp.toLp ((2 : ℕ) : ENNReal) fun Z => f Z.1 * g Z.2
  have hw : w ∈ productDegree m k n l i j := by
    constructor
    · intro Y
      have h : WithLp.toLp ((2 : ℕ) : ENNReal) (fun X => w (X,Y)) = g Y • f := by
        ext X
        exact mul_comm _ _
      rw [h]
      exact Submodule.smul_mem _ _ hf
    · intro X
      change f X • g ∈ V
      exact Submodule.smul_mem V (f X) hg
  intro h
  have hw0 : w = 0 := by simpa only [h,Submodule.mem_bot] using hw
  exact (mul_ne_zero hX hY) (congrArg (fun w : productSliceSpace m k n l => w (X,Y)) hw0)

/-- The product of alternating tests lies in the corresponding bidegree. -/
theorem alternating_test_product_degree {m k n l i j : ℕ}
    (a : Fin i × Bool ↪ Fin m) (b : Fin j × Bool ↪ Fin n) :
    hasBidegree i j (fun (X : fullSlice m k) (Y : fullSlice n l) =>
      alternatingTest a X.val * alternatingTest b Y.val) := by
  constructor
  · intro Y
    have h : WithLp.toLp ((2 : ℕ) : ENNReal) (fun (X : fullSlice m k) =>
        alternatingTest a X.val * alternatingTest b Y.val) =
        alternatingTest b Y.val • res univ k (alternatingTest a) := by
      ext X
      exact mul_comm _ _
    rw [h]
    exact Submodule.smul_mem _ _ (alternatingTest_degree a (fun _ => mem_univ _))
  · intro X
    change alternatingTest a X.val • res univ l (alternatingTest b) ∈ _
    exact Submodule.smul_mem _ _ (alternatingTest_degree b (fun _ => mem_univ _))

/-- The squared norm of the product test is the product of the falling-factorial formulas. -/
theorem alternating_test_product_moment {m k n l i j : ℕ}
    (a : Fin i × Bool ↪ Fin m) (b : Fin j × Bool ↪ Fin n)
    (hk : k ≤ m) (hl : l ≤ n) (hi : i ≤ min k (m-k)) (hj : j ≤ min l (n-l)) :
    smean (univ : Finset (Fin m)) k (fun X =>
      smean (univ : Finset (Fin n)) l (fun Y => (alternatingTest a X * alternatingTest b Y)^2)) =
      ((2 : ℝ)^i * k.descFactorial i * (m-k).descFactorial i / m.descFactorial (2*i)) *
        ((2 : ℝ)^j * l.descFactorial j * (n-l).descFactorial j / n.descFactorial (2*j)) := by
  let I : Finset (Fin m) := univ
  let J : Finset (Fin n) := univ
  let c := smean J l (fun Y => alternatingTest b Y ^ 2)
  have ha := alternatingTest_second_moment a (I := I) (fun _ => mem_univ _)
    (by simpa [I] using hk) (by simpa [I] using hi)
  have hb := alternatingTest_second_moment b (I := J) (fun _ => mem_univ _)
    (by simpa [J] using hl) (by simpa [J] using hj)
  simp only [mul_pow,smean_mul_left]
  change smean I k (fun X => alternatingTest a X ^ 2 * c) = _
  calc
    _ = smean I k (fun X => c * alternatingTest a X ^ 2) :=
      smean_congr fun X _ _ => mul_comm _ _
    _ = ms I k (alternatingTest a) * ms J l (alternatingTest b) := by
      rw [smean_mul_left,mul_comm]
      rfl
    _ = _ := by
      rw [ha,hb]
      simp [I,J]

end WindowSlices

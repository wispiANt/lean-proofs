module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Nat.Choose.Sum
public import Joined.AlternatingTest
public import Joined.Last.Levels
public import Joined.SliceOrbits

@[expose] public section

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

abbrev fullSlice (m k : ℕ) := ((univ : Finset (Fin m)).powersetCard k : Type)

def mapSlice {m k : ℕ} (e : Equiv.Perm (Fin m)) (X : fullSlice m k) :
    fullSlice m k :=
  ⟨X.val.map e.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, (card_map e.toEmbedding).trans (mem_powersetCard.mp X.property).2⟩⟩

/-- The pullback on functions by a permutation of the labels. -/
def slicePull {m k : ℕ} (e : Equiv.Perm (Fin m)) :
    E (univ : Finset (Fin m)) k →ₗ[ℝ] E (univ : Finset (Fin m)) k where
  toFun v := WithLp.toLp ((2 : ℕ) : ENNReal) fun X => v (mapSlice e X)
  map_add' f g := rfl
  map_smul' a f := rfl

private noncomputable def chooseCoeff (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  φ n - ∑ j : Fin n, (n.choose j : ℝ) * chooseCoeff φ j
termination_by n

private theorem chooseCoeff_expansion (φ : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (n.choose j : ℝ) * chooseCoeff φ j) = φ n := by
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ) * chooseCoeff φ j)]
  conv_lhs =>
    rhs
    rw [chooseCoeff]
  ring

/-- A symmetric operator commuting with all label permutations is scalar on each slice degree. -/
theorem slice_equivariant_scalar {m k : ℕ}
    (T : E (univ : Finset (Fin m)) k →ₗ[ℝ] E (univ : Finset (Fin m)) k)
    (hTs : T.IsSymmetric)
    (hT : ∀ (e : Equiv.Perm (Fin m)) (v : E (univ : Finset (Fin m)) k),
      T (slicePull e v) = slicePull e (T v)) :
    ∃ μ : ℕ → ℝ, ∀ (j : ℕ) (x : E (univ : Finset (Fin m)) k),
      x ∈ L (univ : Finset (Fin m)) k j → T x = μ j • x := by
  classical
  let I : Finset (Fin m) := univ
  let K (J : Finset (Fin m)) (X : fullSlice m k) := T (res I k (sub J)) X
  have hcov (e : Equiv.Perm (Fin m)) (J : Finset (Fin m)) (X : fullSlice m k) :
      K (J.map e.toEmbedding) (mapSlice e X) = K J X := by
    have he : slicePull e (res I k (sub (J.map e.toEmbedding))) = res I k (sub J) := by
      ext Y
      change sub (J.map e.toEmbedding) (Y.val.map e.toEmbedding) = sub J Y.val
      simp [sub]
    have h := congrArg (fun z : E I k => z X) (hT e (res I k (sub (J.map e.toEmbedding))))
    rw [he] at h
    exact h.symm
  let pairAt (j d : ℕ) (p : Finset (Fin m) × fullSlice m k) :=
    p.1.card = j ∧ (p.1 ∩ p.2.val).card = d
  let φ (j d : ℕ) : ℝ :=
    if h : ∃ p, pairAt j d p then K (Classical.choose h).1 (Classical.choose h).2 else 0
  have hφ (J : Finset (Fin m)) (X : fullSlice m k) :
      φ J.card (J ∩ X.val).card = K J X := by
    have hex : ∃ p, pairAt J.card (J ∩ X.val).card p := ⟨(J,X),rfl,rfl⟩
    unfold φ
    rw [dite_eq_left hex]
    obtain ⟨hJ,hinter⟩ := Classical.choose_spec hex
    let p := Classical.choose hex
    change K p.1 p.2 = K J X
    have hX : p.2.val.card = X.val.card := by
      rw [(mem_powersetCard.mp p.2.property).2,(mem_powersetCard.mp X.property).2]
    obtain ⟨e,hmapJ,hmapX⟩ := slice_pair_orbit hJ.symm hX.symm hinter.symm
    have hmap : mapSlice e X = p.2 := Subtype.ext hmapX
    have hmapJ' : J.map e.toEmbedding = p.1 := hmapJ
    exact (congrArg₂ K hmapJ'.symm hmap.symm).trans (hcov e J X)
  let c (j : ℕ) : ℕ → ℝ := chooseCoeff (φ j)
  refine ⟨fun j => c j j, fun j x hx => scalar hTs (μ := fun t => c t t) ?_ hx⟩
  intro J _
  have hK : T (res I k (sub J)) =
      ∑ U ∈ J.powerset, c J.card U.card • res I k (sub U) := by
    ext X
    change K J X = _
    rw [← hφ]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, res_apply]
    simp only [sub, mul_ite, mul_one, mul_zero, ← sum_filter]
    have hf : J.powerset.filter (· ⊆ X.val) = (J ∩ X.val).powerset := by
      ext U
      simp [subset_inter_iff]
    rw [hf, sum_powerset_apply_card]
    simpa only [nsmul_eq_mul,c] using (chooseCoeff_expansion (φ J.card) (J ∩ X.val).card).symm
  rw [hK, ← Finset.sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : J ⊆ J)), add_sub_cancel_right]
  apply Submodule.sum_mem
  intro U hU
  have hu := mem_erase.mp hU
  have hsub := mem_powerset.mp hu.2
  exact Submodule.smul_mem _ _ (sub_mem (hsub.trans (subset_univ _))
    (card_lt_card (ssubset_of_subset_of_ne hsub hu.1)))

def slicePerm {m k : ℕ} (e : Equiv.Perm (Fin m)) : Equiv.Perm (fullSlice m k) where
  toFun := mapSlice e
  invFun := mapSlice e.symm
  left_inv X := by
    apply Subtype.ext
    change (X.val.map e.toEmbedding).map e.symm.toEmbedding = X.val
    rw [map_map]
    have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _ :=
      Function.Embedding.ext fun x => e.symm_apply_apply x
    simp [he]
  right_inv X := by
    apply Subtype.ext
    change (X.val.map e.symm.toEmbedding).map e.toEmbedding = X.val
    rw [map_map]
    have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ :=
      Function.Embedding.ext fun x => e.apply_symm_apply x
    simp [he]

private def slicePullIsometry {m k : ℕ} (e : Equiv.Perm (Fin m)) :
    E (univ : Finset (Fin m)) k →ₗᵢ[ℝ] E (univ : Finset (Fin m)) k where
  toLinearMap := slicePull e
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv (slicePerm e) _ _ (fun _ => rfl)

private theorem slice_projection_equivariant {m k : ℕ}
    (W : Submodule ℝ (E (univ : Finset (Fin m)) k))
    (inv : ∀ (e : Equiv.Perm (Fin m)) (x : E (univ : Finset (Fin m)) k),
      x ∈ W → slicePull e x ∈ W)
    (e : Equiv.Perm (Fin m)) (x : E (univ : Finset (Fin m)) k) :
    W.starProjection (slicePull e x) = slicePull e (W.starProjection x) := by
  have hmap (e : Equiv.Perm (Fin m)) : W.map (slicePull e) = W := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact inv e x hx
    · intro x hx
      refine ⟨slicePull e.symm x, inv _ _ hx, ?_⟩
      ext X
      change x (mapSlice e.symm (mapSlice e X)) = x X
      exact congrArg (fun X : fullSlice m k => x X) ((slicePerm e).left_inv X)
  have h := (slicePullIsometry e).map_starProjection W x
  change slicePull e (W.starProjection x) =
    (W.map (slicePull e)).starProjection (slicePull e x) at h
  have hcongr {U U' : Submodule ℝ (E (univ : Finset (Fin m)) k)} (he : U = U')
      (v : E (univ : Finset (Fin m)) k) : U.starProjection v = U'.starProjection v := by
    subst U'
    rfl
  exact (h.trans (hcongr (hmap e) (slicePull e x))).symm

/-- A permutation-invariant subspace of a given degree is either zero or the whole degree. -/
theorem slice_degree_irreducible {m k j : ℕ}
    (W : Submodule ℝ (E (univ : Finset (Fin m)) k)) (hW : W ≤ L (univ : Finset (Fin m)) k j)
    (inv : ∀ (e : Equiv.Perm (Fin m)) (x : E (univ : Finset (Fin m)) k),
      x ∈ W → slicePull e x ∈ W) :
    W = ⊥ ∨ W = L (univ : Finset (Fin m)) k j := by
  classical
  let T := W.starProjection.toLinearMap
  have hsym : T.IsSymmetric := W.starProjection_isSymmetric
  have hc (e : Equiv.Perm (Fin m)) (x : E (univ : Finset (Fin m)) k) :
      T (slicePull e x) = slicePull e (T x) := slice_projection_equivariant W inv e x
  obtain ⟨μ,hμ⟩ := slice_equivariant_scalar T hsym hc
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  have hex : ∃ x ∈ W, x ≠ 0 := by
    by_contra! hz
    exact hbot (le_antisymm (fun x hx => by simpa only [Submodule.mem_bot] using hz x hx) bot_le)
  obtain ⟨x,hx,hx0⟩ := hex
  have hx' : T x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have hμx := hμ j x (hW hx)
  rw [hx'] at hμx
  have hμ1 : μ j = 1 := by
    have hz : (μ j - 1) • x = 0 := by rw [sub_smul, one_smul, ← hμx, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx0)
  refine Or.inr (le_antisymm hW fun y hy => ?_)
  have hh := hμ j y hy
  rw [hμ1,one_smul] at hh
  exact Submodule.starProjection_eq_self_iff.mp hh

private theorem slicePull_monomial {m k : ℕ} (e : Equiv.Perm (Fin m)) (J : Finset (Fin m)) :
    slicePull e (res univ k (sub J)) = res univ k (sub (J.map e.symm.toEmbedding)) := by
  have hm : (J.map e.symm.toEmbedding).map e.toEmbedding = J := by
    let J' : fullSlice m J.card := ⟨J,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    exact congrArg Subtype.val ((slicePerm e).right_inv J')
  ext X
  change sub J (X.val.map e.toEmbedding) = sub (J.map e.symm.toEmbedding) X.val
  calc
    _ = sub ((J.map e.symm.toEmbedding).map e.toEmbedding) (X.val.map e.toEmbedding) := by
      rw [hm]
    _ = _ := by simp [sub]

private theorem slice_filtration_invariant {m k j : ℕ} (e : Equiv.Perm (Fin m))
    (x : E (univ : Finset (Fin m)) k) (hx : x ∈ V univ k j) :
    slicePull e x ∈ V univ k j := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨J,hJ,rfl⟩ := hz
    rw [slicePull_monomial]
    exact sub_mem (subset_univ _) (by simpa using hJ.2)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Label permutations preserve each degree of the slice. -/
theorem slice_degree_invariant {m k j : ℕ} (e : Equiv.Perm (Fin m))
    {x : E (univ : Finset (Fin m)) k} (hx : x ∈ L univ k j) :
    slicePull e x ∈ L univ k j := by
  have hx' : pr univ k j x = x := by simpa only [ite_true] using pr_of_mem (j := j) hx
  rw [← hx']
  have he : slicePull e (pr univ k j x) = pr univ k j (slicePull e x) := by
    rw [pr_apply,pr_apply,map_sub]
    rw [slice_projection_equivariant _ (fun e x hx => slice_filtration_invariant e x hx),
      slice_projection_equivariant _ (fun e x hx => slice_filtration_invariant e x hx)]
  rw [he]
  exact pr_mem _

/-- The permitted permutations acting on one degree. -/
noncomputable def sliceDegreePull {m k j : ℕ} (e : Equiv.Perm (Fin m)) :
    L (univ : Finset (Fin m)) k j →ₗ[ℝ] L (univ : Finset (Fin m)) k j where
  toFun x := ⟨slicePull e x.val, slice_degree_invariant e x.property⟩
  map_add' x y := Subtype.ext (map_add (slicePull e) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (slicePull e) a x.val)

/-- Every equivariant endomorphism of a single real slice is symmetric. -/
theorem slice_equivariant_symmetric {m k : ℕ}
    (T : E (univ : Finset (Fin m)) k →ₗ[ℝ] E (univ : Finset (Fin m)) k)
    (hT : ∀ (e : Equiv.Perm (Fin m)) (v : E (univ : Finset (Fin m)) k),
      T (slicePull e v) = slicePull e (T v)) : T.IsSymmetric := by
  classical
  let b := EuclideanSpace.basisFun (fullSlice m k) ℝ
  have hb (e : Equiv.Perm (Fin m)) (X : fullSlice m k) :
      slicePull e (b (mapSlice e X)) = b X := by
    ext Y
    change b (mapSlice e X) (mapSlice e Y) = b X Y
    simp only [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have he : mapSlice e X = mapSlice e Y ↔ X = Y := (slicePerm e).injective.eq_iff
    simp [he, eq_comm]
  let K (X Y : fullSlice m k) := T (b Y) X
  have hcov (e : Equiv.Perm (Fin m)) (X Y : fullSlice m k) :
      K (mapSlice e X) (mapSlice e Y) = K X Y := by
    have h := congrArg (fun z : E (univ : Finset (Fin m)) k => z X) (hT e (b (mapSlice e Y)))
    rw [hb] at h
    exact h.symm
  have hs (X Y : fullSlice m k) : K X Y = K Y X := by
    have hxy : X.val.card = Y.val.card := by
      rw [(mem_powersetCard.mp X.property).2,(mem_powersetCard.mp Y.property).2]
    obtain ⟨e,hx,hy⟩ := slice_pair_orbit hxy hxy.symm (congrArg card (inter_comm X.val Y.val))
    have heX : mapSlice e X = Y := Subtype.ext hx
    have heY : mapSlice e Y = X := Subtype.ext hy
    exact ((congrArg₂ K heX.symm heY.symm).trans (hcov e X Y)).symm
  have ha : LinearMap.adjoint T = T := by
    apply b.toBasis.ext
    intro Y
    ext X
    change (LinearMap.adjoint T (b Y)) X = T (b Y) X
    rw [← EuclideanSpace.inner_basisFun_real (fullSlice m k) (LinearMap.adjoint T (b Y)) X,
      LinearMap.adjoint_inner_left, EuclideanSpace.basisFun_inner]
    exact hs Y X
  intro x y
  rw [← LinearMap.adjoint_inner_right,ha]

/-- Equivariant maps between two different slice degrees vanish. -/
theorem slice_degrees_nonisomorphic {m k i j : ℕ} (hij : i ≠ j)
    (F : L (univ : Finset (Fin m)) k i →ₗ[ℝ] L (univ : Finset (Fin m)) k j)
    (hF : ∀ (e : Equiv.Perm (Fin m)) (x : L (univ : Finset (Fin m)) k i),
      F (sliceDegreePull e x) = sliceDegreePull e (F x)) : F = 0 := by
  classical
  let U := L (univ : Finset (Fin m)) k i
  let V := L (univ : Finset (Fin m)) k j
  let T := V.subtype ∘ₗ F ∘ₗ U.orthogonalProjectionOnto.toLinearMap
  have hT (e : Equiv.Perm (Fin m)) (x : E (univ : Finset (Fin m)) k) :
      T (slicePull e x) = slicePull e (T x) := by
    have he : U.orthogonalProjectionOnto (slicePull e x) =
        sliceDegreePull e (U.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      exact slice_projection_equivariant U (fun e x hx => slice_degree_invariant e hx) e x
    simp only [T, LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe, he, hF]
    rfl
  obtain ⟨μ,hμ⟩ := slice_equivariant_scalar T (slice_equivariant_symmetric T hT) hT
  ext x : 1
  have hproj : U.orthogonalProjectionOnto (x : E (univ : Finset (Fin m)) k) = x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hz : (F x : E (univ : Finset (Fin m)) k) = μ i • x.val := by
    simpa only [T,LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe, hproj]
      using hμ i x.val x.property
  have hh := L_orth hij.symm (F x).property (x := (F x).val) (y := μ i • x.val)
    (Submodule.smul_mem U _ x.property)
  rw [← hz, inner_self_eq_zero] at hh
  exact Subtype.ext hh

/-- Every degree in the admissible range of a slice is nonzero. -/
theorem slice_degree_nonzero {m k j : ℕ} (hk : k ≤ m) (hj : j ≤ min k (m - k)) :
    L (univ : Finset (Fin m)) k j ≠ ⊥ := by
  classical
  have hjk := (le_min_iff.mp hj).1
  have hjc := (le_min_iff.mp hj).2
  have hjm : 2 * j ≤ m := by omega
  obtain ⟨labels⟩ : Nonempty (Fin j × Bool ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let I : Finset (Fin m) := univ
  have hl : ∀ a, labels a ∈ I := fun _ => mem_univ _
  have hp := alternatingTest_degree (k := k) labels hl
  have hms : 0 < ms I k (alternatingTest labels) := by
    have he := alternatingTest_second_moment labels hl (by simpa [I] using hk)
      (by simpa [I] using hj)
    rw [he]
    have h₁ : (0 : ℝ) < k.descFactorial j := by exact_mod_cast Nat.descFactorial_pos.mpr hjk
    have h₂ : (0 : ℝ) < (I.card - k).descFactorial j := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by simpa [I] using hjc)
    have h₃ : (0 : ℝ) < I.card.descFactorial (2*j) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by simpa [I] using hjm)
    positivity
  intro h
  have hzero : res I k (alternatingTest labels) = 0 := by
    change res I k (alternatingTest labels) ∈ L univ k j at hp
    simpa only [h,Submodule.mem_bot] using hp
  rw [ms_eq,hzero,norm_zero,zero_pow (by decide),zero_div] at hms
  exact (lt_irrefl 0) hms

end WindowSlices

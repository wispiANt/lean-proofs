module
public import Projection

@[expose] public noncomputable section
namespace Shore
open Set Module exteriorPower
variable {F V Z : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Z] [Module F Z]

lemma rank_saturate [Module.Finite F V] (f : V →ₗ[F] Z) (W : Submodule F V) :
    finrank F (W ⊔ LinearMap.ker f : Submodule F V) - finrank F (LinearMap.ker f) =
      finrank F (W.map f) := by
  let S := W ⊔ LinearMap.ker f
  have h : LinearMap.ker f ≤ S := le_sup_right
  have hr : LinearMap.range (S.subtype.domRestrict (LinearMap.ker (f.domRestrict S))) =
      LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨⟨x,h hx⟩,hx⟩,rfl⟩
  have hm : S.map f = W.map f := by
    apply le_antisymm _ (Submodule.map_mono le_sup_left)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨y,hy,by rw [map_add, LinearMap.mem_ker.mp hz, add_zero]⟩
  have eq := rank_split S f
  rw [hr,hm] at eq
  exact Nat.sub_eq_of_eq_add eq.symm

variable {n p q : ℕ} (e : Basis (Fin n) F V) (i : Fin n)
def good (W : Submodule F (⋀[F]^p V)) : Set (powersetCard (Fin n) p) :=
  pivots (e.exteriorPower p) wt (W ⊔ LinearMap.ker (mark e p i)) \
    pivots (e.exteriorPower p) wt (LinearMap.ker (mark e p i))

theorem good_rank (W : Submodule F (⋀[F]^p V)) :
    (good e i W).ncard = finrank F (W.map (mark e p i)) := by
  let _ : Module.Finite F (⋀[F]^p V) := Module.Finite.of_basis (e.exteriorPower p)
  unfold good
  rw [ncard_sdiff (pivots_mono _ _ le_sup_right)]
  exact (congrArg₂ Nat.sub (card_pivots _ wt wt_injective _)
    (card_pivots _ wt wt_injective _)).trans (rank_saturate _ _)

theorem good_avoids {W : Submodule F (⋀[F]^p V)} {I : powersetCard (Fin n) p}
    (h : I ∈ good e i W) : i ∉ I.val := by
  intro hi
  apply h.2
  refine ⟨e.exteriorPower p I,?_,?_⟩
  · apply LinearMap.mem_ker.mpr
    apply wedge_apply_of_not_disjoint e
    exact fun hd => Finset.disjoint_singleton_left.mp hd hi
  · constructor
    · rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
      exact one_ne_zero
    · intro k hk
      by_cases he : I = k
      · rw [he]
      · exact (hk (by rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,
          ite_eq_right he])).elim

private lemma kill_left (x : ⋀[F]^p V) (y : ⋀[F]^q V)
    (h : x ∈ LinearMap.ker (mark e p i)) :
    wedge F V p q x y ∈ LinearMap.ker (mark e (p+q) i) := by
  have hz : (e.exteriorPower 1 (point i) : ExteriorAlgebra F V) * x.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp h)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change (e.exteriorPower 1 (point i) : ExteriorAlgebra F V) * (x.val * y.val) = 0
  rw [← mul_assoc,hz,zero_mul]

private lemma kill_right (x : ⋀[F]^p V) (y : ⋀[F]^q V)
    (h : y ∈ LinearMap.ker (mark e q i)) :
    wedge F V p q x y ∈ LinearMap.ker (mark e (p+q) i) := by
  have hz : (e.exteriorPower 1 (point i) : ExteriorAlgebra F V) * y.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp h)
  rw [← (e.exteriorPower p).sum_repr x,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro I _
  rw [map_smul,LinearMap.smul_apply]
  apply Submodule.smul_mem
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change (e.exteriorPower 1 (point i) : ExteriorAlgebra F V) *
    ((e.exteriorPower p I : ExteriorAlgebra F V) * y.val) = 0
  rw [← mul_assoc, ← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis,
    ExteriorAlgebra.basis_apply_powersetCard,ExteriorAlgebra.basis_apply_powersetCard]
  unfold ExteriorAlgebra.ιMulti_family
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, smul_mul_assoc, mul_assoc]
  rw [← ExteriorAlgebra.basis_eq_coe_basis, ExteriorAlgebra.basis_apply_powersetCard] at hz
  unfold ExteriorAlgebra.ιMulti_family at hz
  rw [hz,mul_zero,smul_zero]

theorem good_union {L : Submodule F (⋀[F]^p V)} {R : Submodule F (⋀[F]^q V)}
    {S : Submodule F (⋀[F]^(p+q) V)}
    (glue : ∀ x ∈ L, ∀ y ∈ R, wedge F V p q x y ∈ S)
    {I : powersetCard (Fin n) p} {J : powersetCard (Fin n) q}
    (hi : I ∈ good e i L) (hj : J ∈ good e i R) (hd : Disjoint I.val J.val) :
    powersetCard.disjUnion hd ∈ good e i S := by
  refine ⟨?_,fun h => ?_⟩
  · obtain ⟨x,hx,hl⟩ := hi.1
    obtain ⟨y,hy,hr⟩ := hj.1
    refine ⟨_,?_,leads_wedge e hl hr hd⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc,d,hdd,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add (wedge F V p q),LinearMap.add_apply,map_add]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (glue a ha c hc))
      (Submodule.mem_sup_right (kill_right e i a d hdd)))
      (Submodule.mem_sup_right (kill_left e i b _ hb))
  · have hm := killed_contains e i _ le_rfl _ h
    rw [powersetCard.coe_disjUnion,Finset.mem_disjUnion] at hm
    exact hm.elim (good_avoids e i hi) (good_avoids e i hj)

end Shore

module

public import KneserGrundy.Pivot

/-! # Extending a leading coordinate to an upper shadow -/

public noncomputable section

namespace KneserGrundy.Pivot

open exteriorPower Finset Module Submodule
open Set.powersetCard (disjUnion permOfDisjoint)

variable {n k l : ℕ} {C : Type} [LinearOrder C]

theorem union_val {a : D n k} {b : D n l} (h : Disjoint a.val b.val) :
    (Set.powersetCard.disjUnion h).val = a.val ∪ b.val := by
  ext j
  exact (Finset.mem_disjUnion (h := h)).trans Finset.mem_union.symm

theorem basis_zero (a : D n k) (b : D n l) (h : ¬Disjoint a.val b.val) :
    wedge ℚ (V n) k l (e n k a) (e n l b) = 0 := by
  apply Subtype.ext
  simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, e, basis_apply,
    ιMulti_family_apply_coe]
  exact ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint ℚ (Pi.basisFun ℚ (Fin n)) a b h

theorem basis_mul (a : D n k) (b : D n l) (h : Disjoint a.val b.val) :
    ∃ r : ℚ, r ≠ 0 ∧ wedge ℚ (V n) k l (e n k a) (e n l b) =
      r • e n (k+l) (Set.powersetCard.disjUnion h) := by
  have H := ExteriorAlgebra.ιMulti_family_mul_of_disjoint ℚ (Pi.basisFun ℚ (Fin n)) a b h
  rcases Int.units_eq_one_or (permOfDisjoint h).sign with hp|hp
  · refine ⟨1,one_ne_zero,?_⟩
    apply Subtype.ext
    rw [hp, one_smul] at H
    simp only [one_smul, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, e, basis_apply,
      ιMulti_family_apply_coe]
    exact H
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    apply Subtype.ext
    rw [hp, Units.smul_def] at H
    simp only [Units.val_neg, Units.val_one, neg_one_smul] at H
    simp only [DirectSum.gMulLHom_apply_apply,
      SetLike.coe_gMul, e, basis_apply, ιMulti_family_apply_coe]
    exact H

theorem wedge_space {L : Finset (Pt n)} {x : E n k} (hx : x ∈ space k L) (y : E n l) :
    wedge ℚ (V n) k l x y ∈ space (k+l) (upper (k+l) L) := by
  rw [space] at hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,rfl⟩ := hv
    rw [← (e n l).sum_repr y, map_sum]
    apply sum_mem
    intro b _
    rw [map_smul]
    apply smul_mem
    by_cases h : Disjoint a.val b.val
    · obtain ⟨r,_,hr⟩ := basis_mul a b h
      rw [hr]
      apply smul_mem
      let d := Set.powersetCard.disjUnion h
      apply subset_span
      refine ⟨d, (mem_indices _ _).mpr (mem_upper.mpr ⟨d.property, a.val,
        (mem_indices _ _).mp ha, ?_⟩), rfl⟩
      rw [show d.val = _ from union_val h]
      exact subset_union_left
    · rw [basis_zero a b h]
      exact zero_mem _
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add, LinearMap.add_apply] using add_mem hu hv
  | smul r u _ hu => simpa only [map_smul, LinearMap.smul_apply] using smul_mem _ r hu

theorem wedge_moved {L : Finset (Pt n)} {g : V n →ₗ[ℚ] V n} (hg : Function.Injective g)
    {x : E n k} (hx : x ∈ moved k L g) (y : E n l) :
    wedge ℚ (V n) k l x y ∈ moved (k+l) (upper (k+l) L) g := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := map_surjective (n := l) (LinearMap.injective_iff_surjective.mp hg) y
  refine ⟨_,wedge_space hu v,?_⟩
  apply Subtype.ext
  simp only [exteriorPower.coe_map, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, map_mul]


theorem wedge_leads {f : Pt n → C}
    (extend : ∀ a c b : Pt n, Disjoint a b → Disjoint c b →
      f (c ∪ b) < f (a ∪ b) → f c < f a)
    {x : E n k} {a : D n k} (hx : Leads f x a) (b : D n l) (h : Disjoint a.val b.val) :
    Leads f (wedge ℚ (V n) k l x (e n l b)) (Set.powersetCard.disjUnion h) := by
  classical
  let d := Set.powersetCard.disjUnion h
  let w := (wedge ℚ (V n) k l).flip (e n l b)
  change Leads f (w x) d
  unfold Leads
  simp only [← Basis.coord_apply]
  rw [← (e n k).sum_repr x, map_sum]
  constructor
  · rw [map_sum, sum_eq_single_of_mem a (mem_univ _)]
    · obtain ⟨r,hr,hw⟩ := basis_mul a b h
      rw [map_smul, map_smul, show w (e n k a) = r • e n (k+l) d from hw, map_smul,
        Basis.coord_apply, Basis.repr_self_apply, ite_eq_left rfl]
      exact mul_ne_zero hx.1 (mul_ne_zero hr one_ne_zero)
    · intro c _ hc
      rw [map_smul, map_smul, show w (e n k c) = _ from LinearMap.flip_apply _ _ _]
      by_cases hd : Disjoint c.val b.val
      · obtain ⟨r,_,hw⟩ := basis_mul c b hd
        have hne : Set.powersetCard.disjUnion hd ≠ d := by
          intro he
          apply hc
          apply Subtype.ext
          have he' := congrArg Subtype.val he
          rw [union_val hd, show d.val = _ from union_val h] at he'
          rw [← union_sdiff_cancel_right hd, he', union_sdiff_cancel_right h]
        rw [hw, map_smul, Basis.coord_apply, Basis.repr_self_apply, ite_eq_right hne,
          smul_zero, smul_zero]
      · rw [basis_zero c b hd, map_zero, smul_zero]
  · intro q hq
    rw [map_sum]
    apply sum_eq_zero
    intro c _
    rw [map_smul, map_smul, show w (e n k c) = _ from LinearMap.flip_apply _ _ _]
    by_cases hd : Disjoint c.val b.val
    · obtain ⟨r,_,hw⟩ := basis_mul c b hd
      rw [hw, map_smul, Basis.coord_apply, Basis.repr_self_apply]
      split
      next he =>
        rw [← he, union_val hd, show d.val = _ from union_val h] at hq
        rw [hx.2 c (extend _ _ _ h hd hq), zero_smul]
      next => rw [smul_zero, smul_zero]
    · rw [basis_zero c b hd, map_zero, smul_zero]

theorem lift_upper {f : Pt n → C}
    (extend : ∀ a c b : Pt n, Disjoint a b → Disjoint c b →
      f (c ∪ b) < f (a ∪ b) → f c < f a)
    {L : Finset (Pt n)} {g : V n →ₗ[ℚ] V n} (hg : Function.Injective g)
    {d : D n (k+l)} (hd : d.val ∈ upper (k+l) (family f (moved k L g))) :
    ∃ x ∈ space (k+l) (upper (k+l) L), Leads f (exteriorPower.map (k+l) g x) d := by
  obtain ⟨_,s,hs,hsd⟩ := mem_upper.mp hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨x,hx,hxa⟩ := (mem_pivots _ _ _).mp ha
  let b : D n l := ⟨d.val \ a.val, by
    rw [Set.powersetCard.mem_iff, card_sdiff_of_subset hsd,
      Set.powersetCard.card_eq, Set.powersetCard.card_eq, Nat.add_sub_cancel_left]⟩
  have h : Disjoint a.val b.val := disjoint_sdiff
  have he : Set.powersetCard.disjUnion h = d :=
    Subtype.ext ((union_val h).trans (union_sdiff_of_subset hsd))
  obtain ⟨z,hz,hz'⟩ := wedge_moved hg hx (e n l b)
  refine ⟨z,hz,?_⟩
  rw [hz', ← he]
  exact wedge_leads extend hxa b h

theorem extend_colex (a c b : Pt n) (ha : Disjoint a b) (hc : Disjoint c b)
    (h : toColex (c ∪ b) < toColex (a ∪ b)) : toColex c < toColex a := by
  have H := (Finset.Colex.toColex_sdiff_lt_toColex_sdiff
    (show b ⊆ c ∪ b from subset_union_right) subset_union_right).mpr h
  rwa [union_sdiff_cancel_right hc, union_sdiff_cancel_right ha] at H

end KneserGrundy.Pivot

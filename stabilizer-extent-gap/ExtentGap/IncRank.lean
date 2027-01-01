module
public import ExtentGap.Code

noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap.Inc
variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}

/-- There are at most this many ways to impose d linear constraints. -/
theorem count_maps [Fintype ((κ → F) →ₗ[F] (Fin d → F))] :
    Fintype.card ((κ → F) →ₗ[F] (Fin d → F)) ≤ 2^(Fintype.card κ * d) := by
  let e := fun f : (κ → F) →ₗ[F] (Fin d → F) => fun i => f (Pi.basisFun F κ i)
  have he : Function.Injective e := fun _ _ h => (Pi.basisFun F κ).ext (congrFun h)
  simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm d]
    using Fintype.card_le_of_injective e he

/-- Linear constraints giving the preimage of the lower space in a small extension. -/
theorem constraints {W V : BCode ι} (h : W ≤ V) (hd : dim V ≤ dim W + d)
    (T : (κ → F) →ₗ[F] (ι → F)) (ht : T.range ≤ V) :
    ∃ f : (κ → F) →ₗ[F] (Fin d → F), ∀ x ∈ f.ker, T x ∈ W := by
  have hn := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq V, Submodule.map_comap_eq_of_le
      (show W ≤ V.subtype.range by rw [Submodule.range_subtype]; exact h)] at hn
  let K := W.mkQ.comp T
  have hr : finrank F K.range ≤ finrank F (Fin d → F) := by
    rw [finrank_pi, Fintype.card_fin]
    unfold K
    rw [LinearMap.range_comp]
    apply (Submodule.finrank_mono (Submodule.map_mono (f := W.mkQ) ht)).trans
    unfold dim at hd
    omega
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hr
  refine ⟨g.comp K.rangeRestrict, ?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hg),
    LinearMap.ker_rangeRestrict, show K = W.mkQ.comp T from rfl,
    LinearMap.ker_comp, Submodule.ker_mkQ]
  exact fun _ h => h

theorem basis_span (A : BCode ι) :
    Submodule.span F (Set.range fun i => (finBasis F A i).val) = A := by
  change Submodule.span F (Set.range (A.subtype ∘ (finBasis F A))) = A
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem dim_product_le (A B : BCode ι) : dim (A*B) ≤ dim A * dim B := by
  let f := fun i : Fin (dim A) × Fin (dim B) =>
    (finBasis F A i.1).val * (finBasis F B i.2).val
  have h : A*B ≤ Submodule.span F (Set.range f) := by
    conv => lhs; rw [← basis_span A, ← basis_span B, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  exact (Submodule.finrank_mono h).trans
    ((finrank_range_le_card (R := F) f).trans_eq (by simp))

/-- Removing d generators loses at most d times the number of generators in
the square, including after restriction to any row set. -/
theorem drop_le (P : (κ → F) →ₗ[F] (ι → F)) (f : (κ → F) →ₗ[F] (Fin d → F))
    (I : Finset ι) :
    dim ((P.range * P.range).map (project I)) ≤
      dim ((f.ker.map P * f.ker.map P).map (project I)) + Fintype.card κ * d := by
  obtain ⟨D,hD⟩ := f.ker.exists_isCompl
  let L := f.ker.map P
  let E := D.map P
  have hE : dim E ≤ d := by
    have hh := Submodule.finrank_add_eq_of_isCompl hD
    have hf := f.finrank_range_add_finrank_ker
    have ha := dim_le_card f.range
    rw [Fintype.card_fin] at ha
    apply (Submodule.finrank_map_le P D).trans
    unfold dim at ha
    omega
  have hp : P.range = L ⊔ E := by
    unfold L E
    rw [← Submodule.map_sup, hD.sup_eq_top, Submodule.map_top]
  have hs : P.range * P.range ≤ L*L ⊔ P.range * E := by
    rw [hp, Submodule.sup_mul, Submodule.mul_sup L, mul_comm E]
    exact sup_le (sup_le le_sup_left
      (le_sup_of_le_right (Submodule.mul_le.mpr fun _ hx _ hy =>
        Submodule.mul_mem_mul (Submodule.mem_sup_left hx) hy))) le_sup_right
  apply (Submodule.finrank_mono (Submodule.map_mono (f := project I) hs)).trans
  rw [Submodule.map_sup]
  apply (dim_sup_le _ _).trans
  apply Nat.add_le_add_left
  apply (Submodule.finrank_map_le _ _).trans
  apply (dim_product_le _ _).trans
  exact Nat.mul_le_mul (P.finrank_range_le.trans_eq (finrank_pi _)) hE

end ExtentGap.Inc

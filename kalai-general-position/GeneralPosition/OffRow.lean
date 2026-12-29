module

public import GeneralPosition.Pool
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

open Set Module
namespace Cascade
variable {d : ℕ} {X : Finset (Point d)} {x : Point d} {S U : Set (Point d)}

theorem GeneralPosition.dimension (hg : GeneralPosition X) (hs : S ⊆ ↑X)
    (hne : S.Nonempty) (hc : S.ncard ≤ d+1) :
    S.ncard = finrank ℝ (vectorSpan ℝ S) + 1 := by
  classical
  let Y := (X.finite_toSet.subset hs).toFinset
  have hy : (Y : Set (Point d)) = S := Set.Finite.coe_toFinset _
  have he : Y.card = S.ncard := by rw [← hy, ncard_coe_finset]
  have hi := hg Y (Finset.coe_subset.mp (hy.subset.trans hs)) (he.trans_le hc)
  have hn : Nonempty ↥Y := (hy.symm ▸ hne : (Y : Set (Point d)).Nonempty).to_subtype
  have hr : range (fun y : ↥Y => (y : Point d)) = S := by rw [← hy]; ext; simp
  have h := hi.finrank_vectorSpan_add_one
  rw [hr, Fintype.card_coe, he] at h
  exact h.symm

theorem Support.affine (h : Support x S) : x ∈ affineSpan ℝ S := by
  rw [← affineSpan_convexHull]
  exact subset_affineSpan ℝ _ h.mem

theorem Support.offRow (h : Support x S) (hg : GeneralPosition X)
    (hs : S ⊆ ↑X) (hu : U ⊆ ↑X) (hd : Disjoint S U) (hc : U.ncard ≤ rowRank S) :
    LinearIndependent ℝ (fun u : ↥U => (vectorSpan ℝ S).mkQ (u.val - x)) := by
  classical
  have hf := X.finite_toSet.subset hu
  let _ := hf.fintype
  have hn : S.Nonempty := convexHull_nonempty_iff.mp ⟨x,h.mem⟩
  have hsize := h.size
  have hl := (vectorSpan ℝ S).finrank_le
  rw [show finrank ℝ (Point d) = d by simp [Point]] at hl
  have hcard := ncard_union_eq hd (X.finite_toSet.subset hs) hf
  unfold rowRank at hc
  have ht := hg.dimension (union_subset hs hu) (hn.mono subset_union_left) (by omega)
  let W := vectorSpan ℝ S
  let V := vectorSpan ℝ (S ∪ U)
  have hw : W ≤ V := vectorSpan_mono ℝ subset_union_left
  have hdim := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at hdim
  change finrank ℝ (V.map W.mkQ) + finrank ℝ (W.submoduleOf V) = finrank ℝ V at hdim
  rw [(W.submoduleOfEquivInf V).finrank_eq, inf_eq_right.mpr hw] at hdim
  have he : V = W ⊔ Submodule.span ℝ ((fun y => y - x) '' U) := by
    have hx := affineSpan_mono ℝ (show S ⊆ S ∪ U from subset_union_left) h.affine
    unfold V W
    rw [← vectorSpan_insert_eq_vectorSpan hx, ← vectorSpan_insert_eq_vectorSpan h.affine,
      vectorSpan_eq_span_vsub_set_right ℝ (mem_insert x (S ∪ U)),
      vectorSpan_eq_span_vsub_set_right ℝ (mem_insert x S)]
    simp [Set.image_union, Submodule.span_union]
  have hbot : W.map W.mkQ = ⊥ := by
    apply bot_unique
    rw [Submodule.map_le_iff_le_comap]
    exact (Submodule.ker_mkQ W).symm.le
  have hh : V.map W.mkQ = Submodule.span ℝ (range (fun u : ↥U => W.mkQ (u.val - x))) := by
    rw [he, Submodule.map_sup, hbot, bot_sup_eq, Submodule.map_span, image_image, image_eq_range]
  rw [linearIndependent_iff_card_eq_finrank_span, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  change U.ncard = finrank ℝ (Submodule.span ℝ (range (fun u : ↥U => W.mkQ (u.val - x))))
  rw [← hh]
  unfold V W at hdim ⊢
  omega

private theorem support_subset (h : Support x S) (hu : Support x U)
    (hi : AffineIndepOn ℝ id (S ∪ U)) : S ⊆ U := by
  classical
  obtain ⟨I,inst,p,w,rfl,hi',hw,ho,he⟩ := h
  rintro _ ⟨i,rfl⟩
  by_contra hn
  let H := affineSpan ℝ ((range p ∪ U) \ {p i})
  have hx : x ∈ H := affineSpan_mono ℝ (show U ⊆ (range p ∪ U) \ {p i} from
    fun y hy => ⟨Or.inr hy, fun h => hn ((show y = p i from h) ▸ hy)⟩) hu.affine
  have hs : ∑ j, w j • (p j - x) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, he, ho, one_smul, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  have hr : ∑ j ∈ Finset.univ.erase i, w j • (p j - x) ∈ H.direction := by
    refine H.direction.sum_mem fun j hj => H.direction.smul_mem _ ?_
    have hp : p j ∈ H := subset_affineSpan ℝ _
      ⟨Or.inl (mem_range_self j), fun h => (Finset.mem_erase.mp hj).1 (hi'.injective h)⟩
    exact AffineSubspace.vsub_mem_direction hp hx
  have hv := (H.direction.smul_mem_iff (hw i).ne').mp
    ((H.direction.add_mem_iff_left hr).mp (hs.symm ▸ H.direction.zero_mem :
      w i • (p i - x) + ∑ j ∈ Finset.univ.erase i, w j • (p j - x) ∈ H.direction))
  have hm : p i ∈ H := by
    simpa using AffineSubspace.vadd_mem_of_mem_direction hv hx
  have hno := hi.notMem_affineSpan_sdiff (show p i ∈ range p ∪ U from Or.inl (mem_range_self i))
  rw [image_id] at hno
  exact hno hm

theorem Support.union_large (h : Support x S) (h' : Support x U) (hg : GeneralPosition X)
    (hs : S ⊆ ↑X) (hu : U ⊆ ↑X) (hne : S ≠ U) : d+1 < (S ∪ U).ncard := by
  classical
  by_contra! hc
  have hf := X.finite_toSet.subset (union_subset hs hu)
  have hi : AffineIndepOn ℝ id (S ∪ U) := by
    have hi' : AffineIndepOn ℝ id (hf.toFinset : Set (Point d)) :=
      hg hf.toFinset (by simpa [← Finset.coe_subset] using union_subset hs hu)
        (by rwa [← ncard_eq_toFinset_card _ hf])
    simpa using hi'
  exact hne (Subset.antisymm (support_subset h h' hi)
    (support_subset h' h (by rwa [union_comm])))

theorem Support.pair_rank (h : Support x S) (h' : Support x U) (hg : GeneralPosition X)
    (hs : S ⊆ ↑X) (hu : U ⊆ ↑X) (hne : S ≠ U) :
    rowRank S + rowRank U ≤ transverse X x := by
  obtain ⟨Y,hy,hf,hc⟩ := exists_subset_ncard_eq (h.union_large h' hg hs hu hne).le
  have hn := (ncard_pos hf).mp (by omega)
  have hh := hg.dimension (hy.trans (union_subset hs hu)) hn hc.le
  have ht : vectorSpan ℝ Y = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [show finrank ℝ (Point d) = d by simp [Point]]
    omega)
  have he : vectorSpan ℝ (S ∪ U) = ⊤ := top_unique (ht ▸ vectorSpan_mono ℝ hy)
  have hj : vectorSpan ℝ S ⊔ vectorSpan ℝ U = ⊤ := by
    have hm := AffineSubspace.vectorSpan_union_of_mem_of_mem ℝ
      (mem_insert x S) (mem_insert x U)
    rw [vectorSpan_insert_eq_vectorSpan h.affine, vectorSpan_insert_eq_vectorSpan h'.affine,
      show insert x S ∪ insert x U = insert x (S ∪ U) by ext; simp; tauto,
      vectorSpan_insert_eq_vectorSpan (affineSpan_mono ℝ subset_union_left h.affine), he] at hm
    exact hm.symm
  have sub {P : Set (Point d)} (hp : Support x P) (ht : P ⊆ ↑X) :
      vectorSpan ℝ (cell X x) ≤ vectorSpan ℝ P := by
    have hsub : cell X x ⊆ convexHull ℝ P := fun _ hy => hy _ ht hp.mem
    simpa only [← direction_affineSpan, affineSpan_convexHull] using vectorSpan_mono ℝ hsub
  have hl := Submodule.finrank_mono (le_inf (sub h hs) (sub h' hu))
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ S) (vectorSpan ℝ U)
  rw [hj, finrank_top, show finrank ℝ (Point d) = d by simp [Point]] at hd
  have hdim (P : Set (Point d)) : finrank ℝ (vectorSpan ℝ P) ≤ d := by
    simpa [Point] using (vectorSpan ℝ P).finrank_le
  have h1 := hdim S
  have h2 := hdim U
  unfold rowRank transverse
  rw [h.size,h'.size]
  omega

end Cascade
